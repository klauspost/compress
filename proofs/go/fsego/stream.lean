import fsego.reader
import fsego.lemmasd
/-! fse's two decoders, and `decompress`. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fsego
local macro "a!" : term => `((by with_reducible assumption))
attribute [local irreducible] reads can got
theorem state_idx {x : UInt16} {n : Nat} (h : (x.toNat : Int) < n) : 0 ≤ (conv x : Int64).toInt ∧ (conv x : Int64).toInt < n := by rw [conv16_i]; omega
theorem at_state (x : UInt16) : (conv x : Int64).toInt.toNat = x.toNat := by rw [conv16_i]; rfl
theorem fin_iff {P : Prop} {x : UInt8} (h : P) : decide (0 < x) = true ↔ P ∧ 0 < (x.toNat : Int) := by
  rw [decide_eq_true_iff, UInt8.lt_iff_toNat_lt]; exact ⟨fun q => ⟨h, Int.ofNat_lt.2 q⟩, fun q => Int.ofNat_lt.1 q.2⟩
theorem fin_not {P : Prop} {b : Bool} {x : UInt8} (h : ¬ b = true) (k : b = true ↔ P) : False ↔ P ∧ 0 < (x.toNat : Int) := ⟨False.elim, fun q => h (k.2 q.1)⟩
macro "d_ptr" d:ident b:ident : tactic => `(tactic| (
  z_dead
  all_goals rcases $d:ident with _ | $d:ident <;> rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip
  all_goals (try simp only [at_state, Int.toNat_natCast] at *)))
theorem decoder.init.correct : decoder.init.spec := by
  intro d b n
  vcgen [decoder.init]
  all_goals go_zeta
  all_goals d_ptr d b
  all_goals with_reducible assumption
go_spec decoder.init.correct
theorem decoder.next.correct : decoder.next.spec := by
  intro d b t
  vcgen [decoder.next]
  all_goals go_zeta
  all_goals d_ptr d b
  all_goals first
    | with_reducible assumption
    | with_reducible exact (state_idx a!).1
    | with_reducible exact (state_idx a!).2
    | exact ⟨rfl, _, a!, rfl⟩
    | skip
go_spec decoder.next.correct
theorem decoder.nextFast.correct : decoder.nextFast.spec := by
  intro d b t
  vcgen [decoder.nextFast]
  all_goals go_zeta
  all_goals d_ptr d b
  all_goals first
    | with_reducible assumption
    | with_reducible exact (state_idx a!).1
    | with_reducible exact (state_idx a!).2
    | exact ⟨rfl, _, a!, rfl⟩
    | skip
go_spec decoder.nextFast.correct
theorem decoder.finished.correct : decoder.finished.spec := by
  intro d b t
  vcgen [decoder.finished]
  all_goals go_zeta
  all_goals d_ptr d b
  all_goals first
    | with_reducible exact (state_idx a!).1
    | with_reducible exact (state_idx a!).2
    | with_reducible exact fin_iff ((iff_true_left trivial).1 a!)
    | with_reducible exact fin_not a! a!
    | skip
go_spec decoder.finished.correct
theorem decoder.final.correct : decoder.final.spec := by
  intro d t
  vcgen [decoder.final]
  all_goals go_zeta
  all_goals s_ptr d
  all_goals (try simp only [at_state, Int.toNat_natCast] at *)
  all_goals first
    | with_reducible exact (state_idx a!).1
    | with_reducible exact (state_idx a!).2
    | skip
go_spec decoder.final.correct
end fsego
