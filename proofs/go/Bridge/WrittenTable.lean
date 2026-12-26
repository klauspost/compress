import Bridge.InputSpec
/-! What `writeCount` has written so far, and what its next step adds: `Numbers` of `InputSpec`, from the front. -/
namespace Zstd.Input
open Zstd.Fse (cells)
/-- The probabilities `a` are written as `bs`, and `most` is what is left to give out, plus 1. `prev`: the last one was 0, and it still has to be said how many more follow. -/
def Wrote (top : Nat) (a : List Int) (most : Nat) (bs : List Bool) (prev : Bool) : Prop :=
  ∀ c z b, (prev = false → z = 0) → Numbers most c b → Numbers top (a ++ (List.replicate z 0 ++ c)) (bs ++ ((if prev then repeats z else []) ++ b))
variable {top most : Nat} {a : List Int} {bs : List Bool}
theorem Wrote.start : Wrote top [] top [] false := fun c z b h n => by rw [h rfl]; simpa using n
theorem Wrote.count {p : Int} (h : Wrote top a most bs false) (h1 : 1 < most) (p0 : p ≠ 0) (p1 : -1 ≤ p) (p2 : p < most) :
    Wrote top (a ++ [p]) (most - cells p) (bs ++ number most (p + 1).toNat) false := fun c z b hz n => by
  have := h _ 0 _ (fun _ => rfl) (.count h1 p0 p1 p2 n)
  rw [hz rfl]; simpa using this
theorem Wrote.zero (h : Wrote top a most bs false) (h1 : 1 < most) : Wrote top (a ++ [0]) most (bs ++ number most 1) true := fun c z b _ n => by
  have := h _ 0 _ (fun _ => rfl) (.zeros (z := z) h1 n)
  simpa using this
theorem repeats_add {z : Nat} : ∀ k, repeats (3 * k + z) = (List.replicate k [true, true]).flatten ++ repeats z := fun k => by
  unfold repeats
  rw [show (3 * k + z) / 3 = k + z / 3 by omega, show (3 * k + z) % 3 = z % 3 by omega, ← List.replicate_append_replicate, List.flatten_append, List.append_assoc]
theorem Wrote.three (h : Wrote top a most bs true) (k : Nat) : Wrote top (a ++ List.replicate (3 * k) 0) most (bs ++ (List.replicate k [true, true]).flatten) true := fun c z b _ n => by
  have := h c (3 * k + z) b (fun q => by cases q) n
  rw [repeats_add, ← List.replicate_append_replicate] at this
  simp only [ite_true, List.append_assoc] at this ⊢; exact this
theorem Wrote.last {z : Nat} (h : Wrote top a most bs true) (hz : z < 3) : Wrote top (a ++ List.replicate z 0) most (bs ++ low z 2) false := fun c z' b hz' n => by
  have := h c z b (fun q => by cases q) n
  rw [hz' rfl]
  have e : repeats z = low z 2 := by unfold repeats; rw [Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz]; rfl
  simpa [e] using this
theorem Wrote.done (h : Wrote top a 1 bs false) : Numbers top a bs := by simpa using h [] 0 [] (fun _ => rfl) .done
/-- The bits of a number, as Go adds them to its 32 bits: the value and how many. `threshold` is `2^k` with `2^k ≤ most < 2 * 2^k`. -/
theorem number_bits {most v k : Nat} (h1 : 2 ^ k ≤ most) (h2 : most < 2 * 2 ^ k) (hv : v ≤ most) :
    let max := 2 * 2 ^ k - 1 - most
    let x := if 2 ^ k ≤ v then v + max else v
    let n := if x < max then k else k + 1
    number most v = low x n ∧ x < 2 ^ n := by
  have e : most.log2 = k := (Nat.log2_eq_iff (by have := Nat.two_pow_pos k; omega)).2 ⟨h1, by rw [Nat.pow_succ]; omega⟩
  have p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold number
  dsimp only
  rw [e, Nat.add_sub_cancel, p]
  by_cases a : v < 2 * 2 ^ k - 1 - most
  · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left a]; exact ⟨rfl, by omega⟩
  · rw [ite_eq_right a]
    by_cases b : v < 2 ^ k
    · rw [ite_eq_left b, ite_eq_right (by omega), ite_eq_right a, p]; exact ⟨rfl, by omega⟩
    · rw [ite_eq_right b, ite_eq_left (by omega), ite_eq_right (by omega), p]; exact ⟨rfl, by omega⟩
end Zstd.Input
