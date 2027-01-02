import Zstd.Dec.Bits
import Zstd.TCB.Variants
/-! The code that `decode` and `decodeSync` share, for each kind of processor: the reads from the stream. The two keep some things in different
registers. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)

/-- Which of the two. -/
inductive U | dec | sync

/-! The registers: the 8 bytes of the stream, how many of their bits are used, how many bytes are before them, and where they are; the cell of each
table; and what is left for the work: `rg` gets the number that a read gives. -/
def rv : V → R | .bmi2 => .ax | _ => .dx
def rr : V → R | .bmi2 => .dx | _ => .bx
def rc : V → R | .bmi2 => .bx | _ => .si
def rp : U → V → R
  | .dec, .amd64 => .r14 | .dec, .bmi2 => .r13 | .dec, .arm64 => .f1 | .sync, .amd64 => .r13 | .sync, .bmi2 => .r12 | .sync, .arm64 => .f3
def rs : V → Part → R
  | .bmi2, .ll => .si | .bmi2, .ml => .di | .bmi2, .off => .r8 | _, .ll => .di | _, .ml => .r8 | _, .off => .r9
def rg : V → R | .bmi2 => .cx | _ => .ax
def rx : U → R | .dec => .r15 | .sync => .r14
def ry : U → R | .dec => .r14 | .sync => .r13
/-- Where the tables are. -/
def rt : U → V → Part → R
  | .dec, .arm64, .ll => .f2 | .dec, .arm64, .ml => .f3 | .dec, .arm64, .off => .f4
  | .sync, .arm64, .ll => .t4 | .sync, .arm64, .ml => .f8 | .sync, .arm64, .off => .f9
  | _, _, .ll => .f1 | _, _, .ml => .f2 | _, _, .off => .f3
/-- The regions of the tables and of the stream. -/
def kt : Part → K | .ll => .k3 | .ml => .k4 | .off => .k5
def ks : U → K | .dec => .k7 | .sync => .k6
/-- What the reads may change. -/
def tmp (u : U) (v : V) : List R := [rv v, rr v, rc v, rp u v, rg v, .cx, rx u, ry u]

/-- What a piece leaves as it is: all registers but those of `cl`, and the memory. -/
structure Keep (cl : List R) (s s' : St) : Prop where
  r : ∀ r, r ∉ cl → s'.get r = s.get r
  m : ∀ k, s'.mem k = s.mem k
theorem Keep.trans {cl s s' s''} (a : Keep cl s s') (b : Keep cl s' s'') : Keep cl s s'' :=
  ⟨fun r h => (b.r r h).trans (a.r r h), fun k => (b.m k).trans (a.m k)⟩
theorem Keep.mono {cl cl' s s'} (a : Keep cl s s') (h : ∀ r, r ∈ cl → r ∈ cl') : Keep cl' s s' := ⟨fun r n => a.r r fun q => n (h r q), a.m⟩
theorem Keep.rfl {cl s} : Keep cl s s := ⟨fun _ _ => Eq.refl _, fun _ => Eq.refl _⟩
/-- Proves a `Keep` of a state that is written out. -/
macro "kp" : tactic => `(tactic| exact ⟨fun r h => by cases r <;> first | rfl | exact absurd (by decide) h, fun k => by cases k <;> rfl⟩)

/-- The code that reads the number of part `p`. -/
def exc {Lab} (u : U) (v : V) (p : Part) : List (Ln Lab) := match v with
  | .amd64 => [.i (.mov .ax (.r (rs v p))), .i (.mov .cx (.r .bx)), .i (.mov (rx u) (.r .dx)), .i (.shlv (rx u) (rx u) .cx), .i (.shr (rx u) (rx u) 1),
      .i (.ubfx .cx .ax 8 8), .i (.shr .ax .ax 32), .i (.add .bx .bx (.r .cx)), .i (.xor .cx .cx (.i 63)), .i (.shrv (rx u) (rx u) .cx), .i (.add .ax .ax (.r (rx u)))]
  | .bmi2 => [.i (.mov .cx (.i 2056)), .i (.bextr (ry u) (rs v p) .cx), .i (.mov (rx u) (.r .ax)), .i (.lea .cx ⟨.k0, .dx, some (ry u), 0, 0, .x1⟩),
      .i (.rolv (rx u) (rx u) .cx), .i (.bzhi (rx u) (rx u) (ry u)), .i (.mov .dx (.r .cx)), .i (.mov .cx (.r (rs v p))), .i (.shr .cx .cx 32), .i (.add .cx .cx (.r (rx u)))]
  | .arm64 => [.i (.mov .ax (.r (rs v p))), .i (.shlv (rx u) .dx .bx), .i (.shr (rx u) (rx u) 1), .i (.ubfx .cx .ax 8 8), .i (.shr .ax .ax 32),
      .i (.add .bx .bx (.r .cx)), .i (.xor .cx .cx (.i 63)), .i (.shrv (rx u) (rx u) .cx), .i (.add .ax .ax (.r (rx u)))]
/-- The load of the next cell. In `decodeSync` on arm64, two of the tables' addresses are in stack slots. -/
def ldc {Lab} (u : U) (v : V) (p : Part) : List (Ln Lab) := match u, v, p with
  | .dec, .arm64, _ | .sync, .arm64, .ll => [.i (.ld 8 (rs v p) ⟨kt p, rt u v p, some (rs v p), 0, 0, .x8⟩)]
  | _, _, _ => [.i (.mov .cx (.r (rt u v p))), .i (.ld 8 (rs v p) ⟨kt p, .cx, some (rs v p), 0, 0, .x8⟩)]
/-- The code that takes the state of part `p` to the next one, on amd64 and arm64. -/
def stc {Lab} (u : U) (v : V) (p : Part) : List (Ln Lab) := (match v with
  | .arm64 => [.i (.ubfx (ry u) (rs v p) 0 8), .i (.shr32 (rs v p) (rs v p) 16), .i (.shlv (rx u) .dx .bx), .i (.shr (rx u) (rx u) 1),
      .i (.add .bx .bx (.r (ry u))), .i (.xor (ry u) (ry u) (.i 63)), .i (.shrv (rx u) (rx u) (ry u)), .i (.add (rs v p) (rs v p) (.r (rx u)))]
  | _ => [.i (.ubfx (ry u) (rs v p) 0 8), .i (.shr32 (rs v p) (rs v p) 16), .i (.mov .cx (.r .bx)), .i (.mov (rx u) (.r .dx)), .i (.shlv (rx u) (rx u) .cx),
      .i (.shr (rx u) (rx u) 1), .i (.add .bx .bx (.r (ry u))), .i (.xor (ry u) (ry u) (.i 63)), .i (.mov .cx (.r (ry u))), .i (.shrv (rx u) (rx u) .cx),
      .i (.add (rs v p) (rs v p) (.r (rx u)))]) ++ ldc u v p
/-- BMI2's code reads the bits of all three at once: here those, and then the state of `p` and, for all but the last, what is left. -/
def tot {Lab} (u : U) : List (Ln Lab) := [.i (.lea (ry u) ⟨.k0, .si, some .di, 0, 0, .x1⟩), .i (.add (ry u) (ry u) (.r .r8)), .i (.ubfx (ry u) (ry u) 0 8),
  .i (.lea .cx ⟨.k0, .dx, some (ry u), 0, 0, .x1⟩), .i (.mov (rx u) (.r .ax)), .i (.mov .dx (.r .cx)), .i (.rolv (rx u) (rx u) .cx), .i (.bzhi (rx u) (rx u) (ry u))]
def stb {Lab} (u : U) (p : Part) : List (Ln Lab) := (match p with
  | .ll => [.i (.bzhi .cx (rx u) .si)]
  | p => [.i (.bzhi .cx (rx u) (rs .bmi2 p)), .i (.shrx (rx u) (rx u) (rs .bmi2 p))]) ++
  ([.i (.shr32 (rs .bmi2 p) (rs .bmi2 p) 16), .i (.add (rs .bmi2 p) (rs .bmi2 p) (.r .cx))] ++ ldc u .bmi2 p)
/-- The next state of all three. -/
def sta {Lab} (u : U) (v : V) : List (Ln Lab) := match v with
  | .bmi2 => tot u ++ (stb u .off ++ (stb u .ml ++ stb u .ll))
  | v => stc u v .ll ++ (stc u v .ml ++ stc u v .off)

/-- The code that refills the 8 bytes: at once if there are 8 more, and else a byte at a time. -/
def fast {Lab} (u : U) (v : V) : List (Ln Lab) := match v with
  | .arm64 => [.i (.shr .ax .bx 3), .i (.sub (rp u v) (rp u v) (.r .ax)), .i (.ld 8 .dx ⟨ks u, rp u v, none, 0, 0, .x1⟩), .i (.sub .si .si (.r .ax)), .i (.and .bx .bx (.i 7))]
  | v => [.i (.mov (rg v) (.r (rr v))), .i (.shr (rg v) (rg v) 3), .i (.sub (rp u v) (rp u v) (.r (rg v))), .i (.ld 8 (rv v) ⟨ks u, rp u v, none, 0, 0, .x1⟩),
      .i (.sub (rc v) (rc v) (.r (rg v))), .i (.and (rr v) (rr v) (.i 7))]
def flc {Lab} (u : U) (v : V) (slow fin : Lab) : List (Ln Lab) := .i (.cmp (rc v) (.i 8)) :: .jcc .lt slow :: (fast u v ++ [.jmp fin])
def slc {Lab} (u : U) (v : V) (slow chk fin : Lab) : List (Ln Lab) := [.i (.cmp (rc v) (.i 0)), .jcc .le chk, .i (.cmp (rr v) (.i 7)), .jcc .le fin,
  .i (.shl (rv v) (rv v) 8), .i (.sub (rp u v) (rp u v) (.i 1)), .i (.sub (rc v) (rc v) (.i 1)), .i (.sub (rr v) (rr v) (.i 8)),
  .i (.ld 1 (rg v) ⟨ks u, rp u v, none, 0, 0, .x1⟩), .i (.or (rv v) (rv v) (.r (rg v))), .jmp slow]
def chc {Lab} (v : V) (over fin : Lab) : List (Ln Lab) := [.i (.cmp (rr v) (.i 64)), .jcc .a over, .jmp fin]

/-- The reader is at byte `c`, and has used `r` bits. -/
structure Rdr (v : V) (N c r : Nat) (s : St) : Prop where
  val : s.get (rv v) = word N c
  r : s.get (rr v) = r
  c : s.get (rc v) = c

variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St} {N c r : Nat}

/-- `bzhi`, whatever is left of its other case. -/
theorem bz {b y z : Nat} {i : Decidable (b % 256 < 64)} (h : b < 64) : @ite _ (b % 256 < 64) i (y % 2 ^ (b % 256)) z = y % 2 ^ b := by
  rw [ite_eq_left (show b % 256 < 64 by omega), Nat.mod_eq_of_lt (show b < 256 by omega)]
theorem pow30 {g b : Nat} (h : g < 2 ^ b) (hb : b < 32) : g < 4294967296 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (show b ≤ 32 by omega))

set_option maxHeartbeats 2000000 in
theorem exc_ok (u : U) (v : V) (p : Part) {w : Nat} (h : Rdr v N c r s) (hw : s.get (rs v p) = w) (wl : w < W64) (hb : w / 256 % 256 < 32) (hr : r < 256)
    (go : ∀ s' g, Got N c r (w / 256 % 256) g → Rdr v N c (r + w / 256 % 256) s' → s'.get (rg v) = w / 4294967296 + g → s'.get (rp u v) = s.get (rp u v) →
      Keep (tmp u v) s s' → Run code W Q rest s') : Run code W Q (exc u v p ++ rest) s := by
  obtain ⟨h1, rfl, rfl⟩ := h
  subst hw
  have g1 := got_shift (N := N) (c := s.get (rc v)) (r := s.get (rr v)) (show s.get (rs v p) / 256 % 256 < 64 by omega)
  have g2 := got_rol (N := N) (c := s.get (rc v)) (r := s.get (rr v)) (show s.get (rs v p) / 256 % 256 < 64 by omega)
  have l1 := pow30 g1.lt hb; have l2 := pow30 g2.lt hb
  have b1 := fun y z i => @bz (s.get (rs v p) / 256 % 256) y z i (by omega)
  rw [← h1] at g1 g2 l1 l2
  simp only [Nat.pow_one] at g1 l1
  cases v <;> cases p <;> dsimp only [rv, rr, rc, rs, St.get] at * <;> cases u <;>
    simp only [exc, rx, ry, rs, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [b1, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv])
    first
      | exact go _ _ g1 ⟨h1, rfl, rfl⟩ rfl rfl (by kp)
      | exact go _ _ g2 ⟨h1, rfl, rfl⟩ rfl rfl (by kp)
end Zstd.Dec
