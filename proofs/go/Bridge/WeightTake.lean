import Bridge.InputFacts
/-! Weights at the start of a longer input. -/
namespace Zstd.Input
/-- `inp` has the weights `ws` in all of its `n` bytes, and no others. -/
def Sole (n : Nat) (inp ws : List Nat) : Prop := Weights n inp ws n ∧ ∀ ws' used, Weights n inp ws' used → ws' = ws
variable {h used : Nat} {tl ws : List Nat}
/-- Compressed weights are in the first `h` bytes. -/
theorem weights_take (hh : h < 128) (hl : h ≤ tl.length) : Weights h tl ws used ↔ Weights h (tl.take h) ws used := by
  have e : (tl.take h).take h = tl.take h := by rw [List.take_take, Nat.min_self]
  constructor <;> intro w <;> cases w with
  | direct a => omega
  | fse _ b l k p g1 g2 t =>
    first
      | exact .fse hh (by rw [List.length_take]; omega) l k (by rw [e]; exact p) (by rw [e]; exact g1) (by rw [e]; exact g2) (by rw [e]; exact t)
      | exact .fse hh hl l k (by rw [e] at p; exact p) (by rw [e] at g1; exact g1) (by rw [e] at g2; exact g2) (by rw [e] at t; exact t)
theorem weights_fits (hh : h < 128) (w : Weights h tl ws used) : 0 < h ∧ h ≤ tl.length ∧ used = h := by
  cases w with
  | direct a => omega
  | fse _ b _ _ _ g1 =>
    refine ⟨Nat.pos_of_ne_zero fun q => g1 ?_, b, rfl⟩
    subst q; simp
/-- The 4 bits at the start are the log of the table minus 5. -/
theorem weights_log (hb : ∀ b ∈ tl, b < 256) (hh : h < 128) (w : Weights h tl ws used) : Huff.stream (tl.take h) % 16 ≤ 1 := by
  cases w with
  | direct a => omega
  | @fse L c n _ _ b l k p =>
    have := (probabilities_iff (l := tl.take h) (k := 0) (fun b hb' => hb b (List.mem_of_mem_take hb')) (by omega)).1 (by simpa using p)
    have := this.2.1
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
    omega
end Zstd.Input
