import Zstd.Enc.Bits
import Zstd.Enc.Code
/-! What the pieces of the encoder's blocks do to the registers and the memory, for each kind of processor. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Enc
open Zstd.Asm
open Zstd.Huff (V)

/-! The registers: the sequence, how many are left, where the output goes, the container and how many bits it has; for each part of a sequence, the
state, the number of extra bits, and the slots of its two tables; and what is left for the work on a part. -/
def rq : V → R | _ => .ax
def rj : V → R | .amd64 => .dx | _ => .cx
def ro : V → R | .amd64 => .bx | _ => .dx
def rc : V → R | .amd64 => .si | _ => .bx
def rn : V → R | .amd64 => .di | _ => .si
def rs : V → Part → R
  | .amd64, .off => .r8 | .amd64, .ml => .r9 | .amd64, .ll => .r10 | _, .off => .di | _, .ml => .r8 | _, .ll => .r9
def rx : V → Part → R
  | .amd64, .off => .r11 | .amd64, .ml => .r12 | .amd64, .ll => .r13 | _, .off => .r10 | _, .ml => .r11 | _, .ll => .r12
def rt : Part → R | .off => .f0 | .ml => .f1 | .ll => .f2
def rb : Part → R | .off => .f3 | .ml => .f4 | .ll => .f5
def u1 : V → Part → R
  | .amd64, .off => .r12 | .amd64, .ml => .r13 | .amd64, .ll => .r14 | _, .off => .r11 | _, .ml => .r12 | _, .ll => .r13
def u2 : V → Part → R
  | .amd64, .off => .r13 | .amd64, .ml => .r14 | .amd64, .ll => .r15 | _, .off => .r12 | _, .ml => .r13 | _, .ll => .r14
/-- The regions of its tables. -/
def kt : Part → K | .off => .k3 | .ml => .k4 | .ll => .k5
def kb : Part → K | .off => .k6 | .ml => .k7 | .ll => .k8

/-- The code that takes the state of part `p` to the next one. -/
def stc (v : V) (p : Part) : List (Ln Lab) := match v with
  | .amd64 => [.i (.ld 1 .cx ⟨.k1, .ax, none, 14 - p.n, 0, .x1⟩), .i (.mov (rx v p) (.r (rt p))), .i (.lea (rx v p) ⟨.k0, rx v p, some .cx, 0, 0, .x8⟩),
      .i (.ld 4 .cx ⟨kt p, rx v p, none, 0, 0, .x1⟩), .i (.add32 .cx .cx (rs v p)), .i (.shr32 .cx .cx 16), .i (.mov (u1 v p) (.i 1)),
      .i (.shlv (u1 v p) (u1 v p) .cx), .i (.dec (u1 v p)), .i (.and (u1 v p) (u1 v p) (.r (rs v p))), .i (.shrv (rs v p) (rs v p) .cx),
      .i (.mov (u2 v p) (.r .cx)), .i (.mov .cx (.r .di)), .i (.shlv (u1 v p) (u1 v p) .cx), .i (.or .si .si (.r (u1 v p))), .i (.add .di .di (.r (u2 v p))),
      .i (.ldsw .cx ⟨kt p, rx v p, none, 4, 0, .x1⟩), .i (.ld 1 (rx v p) ⟨kt p, rx v p, none, 6, 0, .x1⟩), .i (.and (rx v p) (rx v p) (.i 31)),
      .i (.add (rs v p) (rs v p) (.r .cx)), .i (.mov .cx (.r (rb p))), .i (.ld 2 (rs v p) ⟨kb p, .cx, some (rs v p), 0, 0, .x2⟩)]
  | .bmi2 => [.i (.ld 1 (rx v p) ⟨.k1, .ax, none, 14 - p.n, 0, .x1⟩), .i (.mov (u1 v p) (.r (rt p))), .i (.lea (rx v p) ⟨.k0, u1 v p, some (rx v p), 0, 0, .x8⟩),
      .i (.ld 4 (u1 v p) ⟨kt p, rx v p, none, 0, 0, .x1⟩), .i (.add32 (u1 v p) (u1 v p) (rs v p)), .i (.shr32 (u1 v p) (u1 v p) 16),
      .i (.bzhi (u2 v p) (rs v p) (u1 v p)), .i (.shlx (u2 v p) (u2 v p) .si), .i (.or .bx .bx (.r (u2 v p))), .i (.add .si .si (.r (u1 v p))),
      .i (.shrx (rs v p) (rs v p) (u1 v p)), .i (.ldsw (u1 v p) ⟨kt p, rx v p, none, 4, 0, .x1⟩), .i (.ld 1 (rx v p) ⟨kt p, rx v p, none, 6, 0, .x1⟩),
      .i (.and (rx v p) (rx v p) (.i 31)), .i (.add (rs v p) (rs v p) (.r (u1 v p))), .i (.mov (u1 v p) (.r (rb p))),
      .i (.ld 2 (rs v p) ⟨kb p, u1 v p, some (rs v p), 0, 0, .x2⟩)]
  | .arm64 => [.i (.ld 1 (rx v p) ⟨.k1, .ax, none, 14 - p.n, 0, .x1⟩), .i (.adds (rx v p) (rt p) (rx v p) 3),
      .i (.ld 4 (u1 v p) ⟨kt p, rx v p, none, 0, 0, .x1⟩), .i (.add32 (u1 v p) (u1 v p) (rs v p)), .i (.shr32 (u1 v p) (u1 v p) 16),
      .i (.mov (u2 v p) (.i 18446744073709551615)), .i (.shlv (u2 v p) (u2 v p) (u1 v p)), .i (.bic (u2 v p) (rs v p) (u2 v p)),
      .i (.shlv (u2 v p) (u2 v p) .si), .i (.or .bx .bx (.r (u2 v p))), .i (.add .si .si (.r (u1 v p))),
      .i (.shrv (rs v p) (rs v p) (u1 v p)), .i (.ldsw (u1 v p) ⟨kt p, rx v p, none, 4, 0, .x1⟩), .i (.ld 1 (rx v p) ⟨kt p, rx v p, none, 6, 0, .x1⟩),
      .i (.and (rx v p) (rx v p) (.i 31)), .i (.add (rs v p) (rs v p) (.r (u1 v p))), .i (.ld 2 (rs v p) ⟨kb p, rb p, some (rs v p), 0, 0, .x2⟩)]
/-- The code that adds the extra bits of part `p`. -/
def exc (v : V) (p : Part) : List (Ln Lab) := match v with
  | .amd64 => [.i (.ld 4 (u1 v p) ⟨.k1, .ax, none, 8 - 4 * p.n, 0, .x1⟩),
      .i (.mov (u2 v p) (.i 1)), .i (.mov .cx (.r (rx v p))), .i (.shlv (u2 v p) (u2 v p) .cx), .i (.dec (u2 v p)), .i (.and (u1 v p) (u1 v p) (.r (u2 v p))),
      .i (.mov .cx (.r .di)), .i (.shlv (u1 v p) (u1 v p) .cx), .i (.or .si .si (.r (u1 v p))), .i (.add .di .di (.r (rx v p)))]
  | .bmi2 => [.i (.ld 4 (u1 v p) ⟨.k1, .ax, none, 8 - 4 * p.n, 0, .x1⟩), .i (.bzhi (u1 v p) (u1 v p) (rx v p)), .i (.shlx (u1 v p) (u1 v p) .si),
      .i (.or .bx .bx (.r (u1 v p))), .i (.add .si .si (.r (rx v p)))]
  | .arm64 => [.i (.ld 4 (u1 v p) ⟨.k1, .ax, none, 8 - 4 * p.n, 0, .x1⟩), .i (.mov (u2 v p) (.i 18446744073709551615)), .i (.shlv (u2 v p) (u2 v p) (rx v p)),
      .i (.bic (u2 v p) (u1 v p) (u2 v p)), .i (.shlv (u2 v p) (u2 v p) .si), .i (.or .bx .bx (.r (u2 v p))), .i (.add .si .si (.r (rx v p)))]
/-- The code that writes the container, after which `t` parts are still to be added. -/
inductive Left | all | off | none
def rf : Left → R | .all => .r14 | .off => .r11 | .none => .r10
def flc (v : V) (t : Left) : List (Ln Lab) := match v with
  | .amd64 => [.i (.st 8 ⟨.k2, .bx, none, 0, 0, .x1⟩ .si), .i (.mov .cx (.r .di)), .i (.shr .cx .cx 3), .i (.add .bx .bx (.r .cx)), .i (.and .di .di (.i 7)),
      .i (.shl .cx .cx 3), .i (.shrv .si .si .cx)]
  | .bmi2 => [.i (.st 8 ⟨.k2, .dx, none, 0, 0, .x1⟩ .bx), .i (.mov (rf t) (.r .si)), .i (.shr (rf t) (rf t) 3), .i (.add .dx .dx (.r (rf t))),
      .i (.and .si .si (.i 7)), .i (.shl (rf t) (rf t) 3), .i (.shrx .bx .bx (rf t))]
  | .arm64 => [.i (.st 8 ⟨.k2, .dx, none, 0, 0, .x1⟩ .bx), .i (.shr (rf t) .si 3), .i (.add .dx .dx (.r (rf t))),
      .i (.and .si .si (.i 7)), .i (.shl (rf t) (rf t) 3), .i (.shrv .bx .bx (rf t))]
def Left.has : Left → Part → Prop | .all, _ => True | .off, p => p = .off | .none, _ => False

/-- What these pieces leave as it is: where they are in the sequences, the slots, and all memory but the output. -/
structure Same (v : V) (s s' : St) : Prop where
  q : s'.ax = s.ax
  j : s'.get (rj v) = s.get (rj v)
  tt : ∀ p, s'.get (rt p) = s.get (rt p)
  tb : ∀ p, s'.get (rb p) = s.get (rb p)
  m0 : s'.m0 = s.m0
  m1 : s'.m1 = s.m1
  t : ∀ p, s'.mem (kt p) = s.mem (kt p)
  b : ∀ p, s'.mem (kb p) = s.mem (kb p)
theorem Same.trans {v s s' s''} (a : Same v s s') (b : Same v s' s'') : Same v s s'' :=
  ⟨b.q.trans a.q, b.j.trans a.j, fun p => (b.tt p).trans (a.tt p), fun p => (b.tb p).trans (a.tb p), b.m0.trans a.m0, b.m1.trans a.m1,
    fun p => (b.t p).trans (a.t p), fun p => (b.b p).trans (a.b p)⟩
local macro "sm" q:ident t:ident b:ident : tactic => `(tactic| exact ⟨by first | rfl | exact Eq.symm $q, rfl, fun p => by cases p <;> first | rfl | exact Eq.symm $t,
  fun p => by cases p <;> first | rfl | exact Eq.symm $b, rfl, rfl, fun p => by cases p <;> rfl, fun p => by cases p <;> rfl⟩)

variable {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St}

set_option maxHeartbeats 4000000 in
theorem st_regs (v : V) (p : Part) {q t b c S n w a x o B N : Nat} (hq : s.ax = q) (ht : s.get (rt p) = t) (hb : s.get (rb p) = b) (hS : s.get (rs v p) = S)
    (hB : s.get (rc v) = B) (hN : s.get (rn v) = N) (ec : le s.m1 (q + (14 - p.n)) 1 = c)
    (ew : le (s.mem (kt p)) (t + c * 8) 4 = w) (en : (w + S) % W32 % W32 / 2 ^ 16 = n) (hn : n < 64) (ex : le (s.mem (kt p)) (t + c * 8 + 6) 1 = x)
    (ei : (S / 2 ^ n + sx16 (le (s.mem (kt p)) (t + c * 8 + 4) 2)) % W64 = a) (eo : le (s.mem (kb p)) (b + a * 2) 2 = o)
    (r1 : Rd W .k1 (q + (14 - p.n)) 1) (r3 : Rd W (kt p) (t + c * 8) 8) (r6 : Rd W (kb p) (b + a * 2) 2)
    (h1 : q + 16 < 281474976710656) (h3 : t + c * 8 + 8 < 281474976710656) (h6 : b + a * 2 + 2 < 281474976710656) (h7 : S < 65536) (h8 : N < 64)
    (go : ∀ s', Same v s s' → s'.get (ro v) = s.get (ro v) → s'.m2 = s.m2 → s'.get (rc v) = B ||| S % 2 ^ n * 2 ^ (N % 64) % W64 → s'.get (rn v) = N + n →
      s'.get (rs v p) = o → (∀ p', p' ≠ p → s'.get (rs v p') = s.get (rs v p')) → s'.get (rx v p) = x % 32 → (∀ p', p'.n < p.n → s'.get (rx v p') = s.get (rx v p')) →
      Run code W Q rest s') : Run code W Q (stc v p ++ rest) s := by
  have e31 : ∀ y, y &&& 31 = y % 32 := fun y => Nat.and_two_pow_sub_one_eq_mod y 5
  have l1 := low_and hn; have l2 := low_bic (v := S) hn; have l3 := low_bzhi (v := S) hn
  have l4 : (2 ^ n - 1) &&& S = S % 2 ^ n := by rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod ..
  have n6 : n % 64 = n := Nat.mod_eq_of_lt hn
  have l5 := l1; have l6 := l2; rw [n6] at l5 l6
  have wl : S / 2 ^ n ≤ S := Nat.div_le_self ..
  cases p <;> cases v <;> dsimp only [rt, rb, rs, rc, rn, kt, kb, Part.n, St.get, St.mem] at * <;>
    simp only [stc, rx, rt, rb, rs, u1, u2, kt, kb, Part.n, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hq, ht, hb, hS, hB, hN, ec, ew, en, ex, ei, eo, e31, l1, l2, l3, l4, l5, l6, n6])
    refine go _ (by sm hq ht hb) rfl rfl rfl rfl rfl (fun p' h => ?_) rfl fun p' h => ?_ <;> cases p' <;> first | exact absurd rfl h | exact absurd h (by decide) | rfl
/-- The register for how many extra bits the sequence has. -/
def re : V → R | .amd64 => .r14 | _ => .r13
set_option maxHeartbeats 2000000 in
theorem ex_regs (v : V) (p : Part) {q m w B N : Nat} (hq : s.ax = q) (hm : s.get (rx v p) = m) (hB : s.get (rc v) = B) (hN : s.get (rn v) = N)
    (ew : le s.m1 (q + (8 - 4 * p.n)) 4 = w) (r1 : Rd W .k1 (q + (8 - 4 * p.n)) 4) (h1 : q + 16 < 281474976710656) (h2 : m < 64) (h3 : N < 64)
    (go : ∀ s', Same v s s' → s'.get (ro v) = s.get (ro v) → s'.m2 = s.m2 → s'.get (rc v) = B ||| w % 2 ^ m * 2 ^ (N % 64) % W64 → s'.get (rn v) = N + m →
      (∀ p, s'.get (rs v p) = s.get (rs v p)) → (∀ p', p'.n < p.n → s'.get (rx v p') = s.get (rx v p')) →
      Run code W Q rest s') : Run code W Q (exc v p ++ rest) s := by
  have l1 := low_and h2; have l2 := low_bic (v := w) h2; have l3 := low_bzhi (v := w) h2
  have l4 : w &&& (2 ^ m - 1) = w % 2 ^ m := Nat.and_two_pow_sub_one_eq_mod ..
  have m6 : m % 64 = m := Nat.mod_eq_of_lt h2
  have l5 := l1; have l6 := l2; rw [m6] at l5 l6
  cases p <;> cases v <;> dsimp only [rx, rc, rn, Part.n, St.get] at * <;> simp only [exc, rx, u1, u2, Part.n, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hq, hm, hB, hN, ew, l1, l2, l3, l4, l5, l6, m6])
    refine go _ (by sm hq hq hq) rfl rfl rfl rfl (fun p' => ?_) fun p' h => ?_ <;> cases p' <;> first | exact absurd h (by decide) | rfl
set_option maxHeartbeats 1000000 in
theorem fl_regs (v : V) (t : Left) {O B N : Nat} (hO : s.get (ro v) = O) (hB : s.get (rc v) = B) (hN : s.get (rn v) = N) (r2 : Rd W .k2 O 8) (w2 : W.wr .k2 = true)
    (h1 : O + 8 < 281474976710656) (h3 : N < 64)
    (go : ∀ s', Same v s s' → s'.get (ro v) = O + N / 8 → s'.m2 = put s.m2 O 8 (byteOf B) → s'.get (rc v) = B / 2 ^ (N / 8 * 8 % 64) → s'.get (rn v) = N % 8 →
      (∀ p, s'.get (rs v p) = s.get (rs v p)) → (∀ p, t.has p → s'.get (rx v p) = s.get (rx v p)) → (t = .all → s'.get (re v) = s.get (re v)) →
      Run code W Q rest s') : Run code W Q (flc v t ++ rest) s := by
  have e7 : N &&& 7 = N % 8 := Nat.and_two_pow_sub_one_eq_mod N 3
  cases v <;> dsimp only [ro, rc, rn, St.get] at * <;> cases t <;> simp only [flc, rf, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hO, hB, hN, e7])
    refine go _ (by sm hO hO hO) rfl rfl rfl rfl (fun p => ?_) (fun p h => ?_) fun h => ?_ <;> first | rfl | (cases p <;> first | rfl | cases h) | cases h
end Zstd.Enc
