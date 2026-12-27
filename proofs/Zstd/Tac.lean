import Zstd.Machine
/-! What the proofs about blocks of code share: arithmetic, bytes of memory, and the tactics that run the code. -/
namespace Zstd.Asm

/-! ### Arithmetic -/
theorem sub_nw {a b : Nat} (h : a < W64) (h' : b ≤ a) : (((a : Int) - (b : Int)) % W64).toNat = a - b := by omega
theorem dec_nw {a : Nat} (h : a < W64) (h' : 1 ≤ a) : (((a : Int) - 1) % W64).toNat = a - 1 := by omega
theorem mod64 {a : Nat} (h : a < W64) : a % W64 = a := Nat.mod_eq_of_lt h
theorem slt_def (a b : Nat) : slt a b = decide ((a + 9223372036854775808) % W64 < (b + 9223372036854775808) % W64) := by unfold slt; rfl
/-- A signed compare of two numbers that are not negative. -/
theorem slt_nn {a b : Nat} (ha : a < 9223372036854775808) (hb : b < 9223372036854775808) : slt a b = decide (a < b) := by
  rw [slt_def]; exact decide_eq_decide.mpr (by omega)

theorem sx16_mod {v : Nat} (h : v < 65536) : sx16 v % 65536 = v := by unfold sx16; split <;> omega
theorem and_ffff (v : Nat) : v &&& 65535 = v % 65536 := Nat.and_two_pow_sub_one_eq_mod v 16
/-! ### Bytes -/
theorem le_lt (m : Nat → Byte) (a w : Nat) : le m a w < 256 ^ w := by
  induction w generalizing a with
  | zero => simp [le_zero, le_succ]
  | succ w ih => have := ih (a + 1); have := (m a).isLt; rw [Nat.pow_succ]; simp only [le_zero, le_succ]; omega
theorem le_lt1 (m : Nat → Byte) (a : Nat) : le m a 1 < 256 := le_lt m a 1
theorem le_lt2 (m : Nat → Byte) (a : Nat) : le m a 2 < 65536 := le_lt m a 2
theorem le_lt8 (m : Nat → Byte) (a : Nat) : le m a 8 < W64 := le_lt m a 8
theorem le_congr {m m' : Nat → Byte} {a w} (h : ∀ j, j < w → m (a + j) = m' (a + j)) : le m a w = le m' a w := by
  induction w generalizing a with
  | zero => rw [le_zero, le_zero]
  | succ w ih =>
    simp only [le_zero, le_succ]; rw [ih (a := a + 1) fun j hj => by rw [show a + 1 + j = a + (j + 1) by omega]; exact h _ (by omega)]
    have := h 0 (by omega); simp only [Nat.add_zero] at this; rw [this]
/-- A load of what a store left. -/
theorem le_byteOf {m : Nat → Byte} {v : Nat} : ∀ {w a j : Nat}, (∀ i, i < w → m (a + i) = byteOf v (j + i)) → le m a w = v / 256 ^ j % 256 ^ w
  | 0, _, _, _ => by simp [le_zero, le_succ, Nat.mod_one]
  | w + 1, a, j, h => by
    have h0 := h 0 (by omega)
    have := le_byteOf (m := m) (v := v) (w := w) (a := a + 1) (j := j + 1) fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by omega, h _ (by omega)]; congr 1; omega
    simp only [Nat.add_zero] at h0
    simp only [le_zero, le_succ, this, h0, byteOf, BitVec.toNat_ofNat]
    rw [Nat.pow_succ 256 j, ← Nat.div_div_eq_div_mul, Nat.pow_succ 256 w, Nat.mul_comm (256 ^ w), Nat.mod_mul]
theorem le_put {m : Nat → Byte} {a w v : Nat} (h : v < 256 ^ w) : le (put m a w (byteOf v)) a w = v := by
  have := le_byteOf (m := put m a w (byteOf v)) (v := v) (w := w) (a := a) (j := 0) fun i hi => by
    simp only [put]; rw [ite_eq_left (by omega)]; congr 1; omega
  rw [this, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h]
/-- A store of the low bytes of a register. -/
theorem le_put_mod {m : Nat → Byte} {a w v : Nat} : le (put m a w (byteOf v)) a w = v % 256 ^ w := by
  have := le_byteOf (m := put m a w (byteOf v)) (v := v) (w := w) (a := a) (j := 0) fun i hi => by
    simp only [put]; rw [ite_eq_left (by omega)]; congr 1; omega
  rw [this, Nat.pow_zero, Nat.div_one]
/-- A load elsewhere. -/
theorem le_put_ne {m : Nat → Byte} {a w b n : Nat} {f} (h : b + n ≤ a ∨ a + w ≤ b) : le (put m a w f) b n = le m b n :=
  le_congr fun j hj => by simp only [put]; rw [ite_eq_right (by omega)]
theorem le_one {m : Nat → Byte} {a : Nat} : le m a 1 = (m a).toNat := by simp [le_zero, le_succ]
theorem le_mod1 {m : Nat → Byte} {a} : le m a 1 % 256 = le m a 1 := Nat.mod_eq_of_lt (le_lt1 m a)
theorem le_mod2 {m : Nat → Byte} {a} : le m a 2 % 65536 = le m a 2 := Nat.mod_eq_of_lt (le_lt2 m a)

/-- Drops each `% 2^64` that omega shows does nothing. -/
macro "nw" : tactic => `(tactic| try simp (disch := omega) only [sub_nw, dec_nw, mod64, le_mod1, le_mod2, Nat.add_zero, Nat.zero_add, Nat.sub_zero,
  Nat.reducePow, Nat.reduceMul])

/-! ### Running the code -/
/-- Shows the code of a block. -/
macro "uc" : tactic => `(tactic| conv => arg 4; whnf)
/-- One instruction, whose bounds omega proves from the context, or `simp` and omega from the hypotheses that `Run` was given. `Run.i ?_ ?_` comes first, so that at a jump, where
`xs` ends, this fails before it tries to prove anything. -/
macro "x1" : tactic => `(tactic|
  (refine Run.i ?_ ?_
   · first | exact trivial | exact rfl | (dsimp only [ok, Rd, St.set, St.get, St.src, St.fl, St.fls, St.idx, St.mem, Sc.mul, St.ea]; nw; first | omega | (refine And.intro ?_ ?_ <;> first | assumption | omega))
   dsimp only [next, St.set, St.get, St.src, St.fl, St.fls, St.idx, St.mem, St.setm, Sc.mul, St.ea]
   nw))
/-- All instructions up to a jump. -/
macro "xs" : tactic => `(tactic| repeat x1)
theorem Run.br {Lab} {code : Lab → List (Ln Lab)} {W Q s k l c} (b : Bool) (h : holds s k = some b)
    (t : b = true → Run code W Q (code l) s) (f : b = false → Run code W Q c s) : Run code W Q (.jcc k l :: c) s := by
  cases b
  · exact .not h (f rfl)
  · exact .taken h (t rfl)
/-- A conditional jump, as two goals with the condition or its negation. -/
macro "xj" h:ident : tactic => `(tactic|
  (refine Run.br _ rfl ?_ ?_ <;> intro $h:ident <;>
   try simp only [Option.map_some, Option.bind_some, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_false_iff,
     decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false, St.get] at $h:ident <;>
   try dsimp only))
/-- The same after a compare of two numbers that are not negative, but are taken as signed. -/
macro "xl" h:ident : tactic => `(tactic|
  (xj $h <;> rw [slt_nn (by omega) (by omega)] at $h:ident <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at $h:ident))
theorem Run.mono {Lab} {code : Lab → List (Ln Lab)} {W} {P P' : St → Prop} (hp : ∀ t, P t → P' t) {c s} (h : Run code W P c s) : Run code W P' c s := by
  induction h with
  | ret h => exact .ret (hp _ h)
  | i o _ ih => exact .i o ih
  | jmp _ ih => exact .jmp ih
  | taken o _ ih => exact .taken o ih
  | not o _ ih => exact .not o ih
end Zstd.Asm
