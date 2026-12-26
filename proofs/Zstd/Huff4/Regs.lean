import Zstd.Huff.Bits
import Zstd.Huff4.Code
/-! What the blocks of the four-stream loops do to the registers and the output, for each kind of processor and each stream. -/
namespace Zstd.Huff4
open Zstd.Asm Zstd.Huff

/-- The register of stream `i` for its bits, for where it writes, and for where its window is; those of the shift, the table and the end of the batch. -/
def rb : V → S → R
  | .bmi2, .s0 => .ax | .bmi2, .s1 => .r9 | .bmi2, .s2 => .r10 | .bmi2, .s3 => .r11
  | _, .s0 => .si | _, .s1 => .r8 | _, .s2 => .r10 | _, .s3 => .r12
def ro : V → S → R
  | .bmi2, .s0 => .bx | .bmi2, .s1 => .si | .bmi2, .s2 => .di | .bmi2, .s3 => .r8
  | _, .s0 => .bx | _, .s1 => .di | _, .s2 => .r9 | _, .s3 => .r11
def ri : S → R | .s0 => .f0 | .s1 => .f1 | .s2 => .f2 | .s3 => .f3
def rp : V → R | .bmi2 => .cx | _ => .ax

/-- The code of symbol `j` of stream `i`. -/
def symc (v : V) (j : Nat) (i : S) : List (Ln Lab) := match v with
  | .amd64 => [.i (.mov .cx (.r .ax)), .i (.mov .r13 (.r (rb v i))), .i (.shrv .r13 .r13 .cx), .i (.ld 2 .cx ⟨.k2, .dx, some .r13, 0, 0, .x2⟩),
      .i (.shlv (rb v i) (rb v i) .cx), .i (.shr .cx .cx 8), .i (.st 1 ⟨.k3, ro v i, none, j, 0, .x1⟩ .cx)]
  | .bmi2 => [.i (.shrx .r12 (rb v i) .cx), .i (.ld 2 .r12 ⟨.k2, .dx, some .r12, 0, 0, .x2⟩), .i (.shlx (rb v i) (rb v i) .r12),
      .i (.shr .r12 .r12 8), .i (.st 1 ⟨.k3, ro v i, none, j, 0, .x1⟩ .r12)]
  | .arm64 => [.i (.shrv .r13 (rb v i) .ax), .i (.ld 2 .cx ⟨.k2, .dx, some .r13, 0, 0, .x2⟩), .i (.shlv (rb v i) (rb v i) .cx),
      .i (.shr .cx .cx 8), .i (.st 1 ⟨.k3, ro v i, none, j, 0, .x1⟩ .cx)]
/-- The code that reads the window of stream `i` anew. -/
def relc (v : V) (i : S) : List (Ln Lab) := match v with
  | .amd64 => [.i (.ctz (rb v i) (rb v i)), .i (.mov .cx (.r (rb v i))), .i (.and .cx .cx (.i 7)), .i (.shr (rb v i) (rb v i) 3), .i (.mov .r13 (.r (ri i))),
      .i (.sub .r13 .r13 (.r (rb v i))), .i (.mov (ri i) (.r .r13)), .i (.ld 8 (rb v i) ⟨.k4, .r13, none, 0, 0, .x1⟩), .i (.or (rb v i) (rb v i) (.i 1)),
      .i (.shlv (rb v i) (rb v i) .cx)]
  | .bmi2 => [.i (.ctz (rb v i) (rb v i)), .i (.mov .r12 (.r (rb v i))), .i (.and .r12 .r12 (.i 7)), .i (.shr (rb v i) (rb v i) 3), .i (.mov .r13 (.r (ri i))),
      .i (.sub .r13 .r13 (.r (rb v i))), .i (.mov (ri i) (.r .r13)), .i (.ld 8 (rb v i) ⟨.k4, .r13, none, 0, 0, .x1⟩), .i (.or (rb v i) (rb v i) (.i 1)),
      .i (.shlx (rb v i) (rb v i) .r12)]
  | .arm64 => [.i (.ctz (rb v i) (rb v i)), .i (.and .cx (rb v i) (.i 7)), .i (.shr (rb v i) (rb v i) 3), .i (.sub (ri i) (ri i) (.r (rb v i))),
      .i (.ld 8 (rb v i) ⟨.k4, ri i, none, 0, 0, .x1⟩), .i (.or (rb v i) (rb v i) (.i 1)), .i (.shlv (rb v i) (rb v i) .cx)]

/-- What a block about stream `i` leaves as it is, but for the output and the stream's window. -/
structure Same (v : V) (i : S) (s s' : St) : Prop where
  peek : s'.get (rp v) = s.get (rp v)
  tbl : s'.dx = s.dx
  inner : s'.f4 = s.f4
  op : ∀ x, s'.get (ro v x) = s.get (ro v x)
  bits : ∀ x, x ≠ i → s'.get (rb v x) = s.get (rb v x)
  ip : ∀ x, x ≠ i → s'.get (ri x) = s.get (ri x)
  m0 : s'.m0 = s.m0
  m1 : s'.m1 = s.m1
  m2 : s'.m2 = s.m2
  m4 : s'.m4 = s.m4

variable {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St}

local macro "four" : tactic => `(tactic| (intro x; cases x <;> first | exact fun _ => rfl | rfl | exact fun h => absurd rfl h))
theorem sym_regs (v : V) (i : S) {j L B A t x y : Nat} (hL : 1 ≤ L ∧ L ≤ 11) (hp : s.get (rp v) = 64 - L) (hb : s.get (rb v i) = B) (ha : s.get (ro v i) = A)
    (ht : s.dx = t) (pk : B / 2 ^ (64 - L) = x) (e : le s.m2 (t + x * 2) 2 = y) (r2 : Rd W .k2 (t + x * 2) 2) (r3 : Rd W .k3 (A + j) 1) (w3 : W.wr .k3 = true)
    (u2 : t + x * 2 < 281474976710656) (u3 : A + j < 281474976710656)
    (go : ∀ s', Same v i s s' → s'.get (ri i) = s.get (ri i) → s'.get (rb v i) = B * 2 ^ (y % 64) % W64 → s'.m3 = put s.m3 (A + j) 1 (byteOf (y / 256)) →
      Run code W Q rest s') : Run code W Q (symc v j i ++ rest) s := by
  have hp' : (64 - L) % 64 = 64 - L := by omega
  cases i <;> cases v <;> dsimp only [rb, ro, ri, rp, St.get] at * <;> simp only [symc, rb, ro, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hp, hb, ha, ht, hp', pk, e])
    exact go _ ⟨by first | rfl | exact hp.symm, by first | rfl | exact ht.symm, rfl, by intro x; cases x <;> first | rfl | exact ha.symm, by four, by four, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

theorem rel_regs (v : V) (i : S) {N o c b : Nat} (hb : s.get (rb v i) = scont N o c) (hp : s.get (ri i) = b + o) (hc : c < 64) (ho : c / 8 ≤ o)
    (e : le s.m4 (b + (o - c / 8)) 8 = win N (o - c / 8)) (r4 : Rd W .k4 (b + (o - c / 8)) 8) (u4 : b + o < 281474976710656)
    (go : ∀ s', Same v i s s' → s'.get (ri i) = b + (o - c / 8) → s'.get (rb v i) = scont N (o - c / 8) (c % 8) → s'.m3 = s.m3 →
      Run code W Q rest s') : Run code W Q (relc v i ++ rest) s := by
  have e1 := ctz_scont (N := N) (o := o) hc
  have e2 : c &&& 7 = c % 8 := Nat.and_two_pow_sub_one_eq_mod c 3
  have e3 : c % 8 % 64 = c % 8 := by omega
  have e4 : b + o - c / 8 = b + (o - c / 8) := by omega
  have wl := scont_lt N o c
  cases i <;> cases v <;> dsimp only [rb, ro, ri, rp, St.get] at * <;> simp only [relc, rb, ri, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hb, hp, e, e1, e2, e3, e4])
    exact go _ ⟨rfl, rfl, rfl, by four, by four, by four, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
end Zstd.Huff4
