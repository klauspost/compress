import fsego.lemmasw
import fsego.table
import fsego.decompress
import fsego.ncount
/-! fse's `Decompress` reads the weights that the input has, and an error means that it has none. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace fsego
attribute [local irreducible] valid table sole few read low6 decoded nothing weighs weightless behind
theorem off_zero {r : Option byteReader} (h : (r.getD default).off.toInt = 0) : (r.getD default).off = 0 := Int64.toInt_inj.1 h
theorem byteReader.init.correct : byteReader.init.spec := by
  intro b s
  vcgen [byteReader.init]
  all_goals z_ptr
  all_goals first
    | exact Option.some_ne_none _
    | rfl
    | (rename_i h _; exact (congrArg (fun x : Option byteReader => (x.getD default).b) h).symm)
    | trace_state
go_spec byteReader.init.correct
theorem unread.correct : unread.spec := by
  intro b s
  vcgen [unread]
  all_goals try go_auto
  all_goals
    have h : (eq s b.b ∧ 0 ≤ b.off.toInt) ∧ b.off.toInt ≤ b.b.data.size := by assumption
    obtain ⟨⟨e, h0⟩, h1⟩ := h
    have e : s = b.b := e
    subst e
    first | exact behind_of ⟨h0, h1⟩ a! | (rw [Slice.toInt_len]; exact h1)
go_spec unread.correct
/-- What is left of the conditions: `fsego/lemmasw.lean` has a lemma for each. -/
macro "w_end" : tactic => `(tactic| (
  all_goals first
    | with_reducible assumption
    | with_reducible contradiction
    | with_reducible exact Int.le_refl _
    | with_reducible exact size0
    | with_reducible exact eq_rfl
    | with_reducible rfl
    | with_reducible exact kept.valid a! a!
    | with_reducible exact kept.log6 a! a!
    | with_reducible exact out_zero a! a! a!
    | with_reducible exact limit_eq a! a! a!
    | with_reducible exact behind_lt a! a! a!
    | with_reducible exact weighs_of a! a! a! a! a! a! a! a! a!
    | with_reducible exact weightless_err a! a! a!
    | with_reducible exact weightless_nothing a! a! a! a! a! ((a! : ¬ _ = none → nothing _ _) a!)
    | with_reducible exact weightless_long a! a! a! a! a! a! a!
    | with_reducible exact weightless_sole a! a! a! (kept.sole a! ((a! : ¬ _ = none → sole _) a!))
    | (show Int64.toInt 0 = 0; decide)
    | (show 0 ≤ Int64.toInt 0; decide)
    | trace_state))
set_option maxRecDepth 4000 in
theorem Decompress.correct : Decompress.spec := by
  intro b s
  vcgen [Decompress]
  all_goals z_dead
  all_goals go_zeta
  z_all
    z_ptr
    all_goals try simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none, ne_eq] at *
    all_goals z_ptr
    all_goals z_none
    all_goals try simp only [Option.isSome_none, Bool.false_eq_true, eq_self, true_implies, not_true_eq_false, false_and, false_implies] at *
    all_goals z_ands
    -- The reader is at the start.
    all_goals try
      have z := off_zero a!
      simp only [z] at *
    all_goals w_end
end fsego
