import decgo.lemmasy
import decgo.decode
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace decgo
local macro "a!" : term => `((by with_reducible assumption))
attribute [local irreducible] room spare good few syncs written rejected same start
set_option maxRecDepth 8000 in
theorem sequenceDecs.canUseDictAsHist.correct : sequenceDecs.canUseDictAsHist.spec := by
  intro s hist bound
  vcgen [sequenceDecs.canUseDictAsHist]
  all_goals go_zeta
  all_goals z_dead
  all_goals rcases s with _ | s
  all_goals rename (_ ∧ _) ∧ _ => h
  all_goals first
    | exact absurd rfl h.1.1
    | exact Option.some_ne_none _
    | skip
  all_goals repeat with_reducible cases (by assumption : some _ = some _)
  all_goals try simp only [Option.getD_some] at h ⊢
  all_goals first
    | exact dict_ok a! h.1.2
    | exact no_hist a!
theorem sequenceDecs.syncOutCap.correct : sequenceDecs.syncOutCap.spec := by
  intro s
  vcgen [sequenceDecs.syncOutCap]
  all_goals go_zeta
  all_goals z_dead
  all_goals rcases s with _ | s
  all_goals z_ptr
  all_goals first
    | with_reducible contradiction
    | with_reducible exact room_min a! a! a! a! a!
    | with_reducible exact room_all a!
attribute [spec] bitReader.close.correct.triple
go_spec sequenceDecs.canUseDictAsHist.correct
go_spec sequenceDecs.syncOutCap.correct
theorem sequenceDecs.useSafeDecodeSync.correct : sequenceDecs.useSafeDecodeSync.spec := by
  intro s
  vcgen [sequenceDecs.useSafeDecodeSync]
  all_goals go_zeta
  all_goals z_dead
  all_goals rcases s with _ | s
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible contradiction
    | skip
  all_goals try simp only [decide_eq_true_eq] at *
  all_goals exact spare_of ⟨⟨a!, a!⟩, ⟨a!, a!⟩, ⟨a!, a!⟩, a!, a!⟩ a! a! (fun h => by first | with_reducible exact absurd h a! | with_reducible assumption) (fun h => by first | with_reducible exact absurd h a! | with_reducible exact absurd (some_sync h) a! | with_reducible assumption)
go_spec sequenceDecs.useSafeDecodeSync.correct
attribute [spec] bitReader.close.correct.triple sequenceDecs.canUseDictAsHist.correct.triple sequenceDecs.syncOutCap.correct.triple sequenceDecs.useSafeDecodeSync.correct.triple
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem sequenceDecs.decodeSyncSimple.correct : sequenceDecs.decodeSyncSimple.spec := by
  intro s hist
  vcgen +jp [sequenceDecs.decodeSyncSimple]
  all_goals try (rename_i h a e _ _ _ _ _; subst e; exact mb_nonneg (s := a) h.1.1.2)
  all_goals z_one
    z_dead
    all_goals go_zeta
    all_goals z_dead
    all_goals rcases s with _ | s
    all_goals z_ptr
    all_goals try simp only [Go2Lean.natCast_eq_cast] at *
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | skip
    all_goals z_none
    all_goals try simp only [true_implies, forall_const, not_true_eq_false, false_implies, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, not_false_eq_true] at *
    all_goals try with_reducible contradiction
    all_goals z_ands
    all_goals z_dead
    all_goals first
      | with_reducible assumption
      | exact same_self
      | with_reducible exact good_zero a!
      | with_reducible exact few_zero a! a! a! a! a!
      | exact absurd (len_int s.out) (by omega)
      | skip
    all_goals try have f : Fit s := ⟨⟨a!, a!⟩, ⟨a!, a!⟩, ⟨a!, a!⟩, a!, a!⟩
    all_goals first
      | with_reducible exact mb_nonneg f.window
      | skip
    all_goals try have C := cap_of (by assumption)
    all_goals try have B := before_of (by assumption)
    all_goals try have R := roomy f a! a! (zero_of a! a!) C
    all_goals first
      | with_reducible exact Int.le_refl _
      | with_reducible exact B.short a! a!
      | with_reducible exact win_ok f.window B
      | (have := R.1; have := lits32.2; omega)
      | (have := R.2.1; omega)
      | with_reducible exact spare_lit ((by with_reducible assumption : ¬ _ = true → spare s) a!)
      | skip
    all_goals try have E := ends f a! a! a! a! B a! a! (zero_of a! a!) C a! a!
    all_goals first
      | with_reducible exact rejected_ret E a!
      | with_reducible exact rejected_ret E (by decide)
      | exact rejected_lim E rfl (over_max f.window a!)
      | exact rejected_used E (by first | with_reducible assumption | exact (by with_reducible assumption : ¬ _ = none → ¬ _) a!)
      | skip
    all_goals first
      | exact rejected_lim E rfl (have h := (limit_of E.rest (by assumption)).1 a!; over_limit f.limit.1 h.1 h.2)
      | exact rejected_lim E rfl (have h := limit_now E.rest (by assumption); over_limit f.limit.1 h.1 h.2)
      | exact written_of E rfl a! f.window f.limit.1 a! (fun h => absurd ((limit_of E.rest (by assumption)).2 h) a!) a! a! a! a! a! a!
      | skip
    all_goals try have I := indexes E rfl a!
    all_goals try have L := congrArg (fun l : Slice UInt8 => Int64.toInt l.len) E.same
    all_goals try have M := congrArg (fun l : Slice UInt8 => (l.data.size : Int)) E.same
    all_goals try have := len_int s.literals
    all_goals try have := lits32.2
    all_goals try have := R.2.1
    all_goals try dsimp only at L M
    all_goals try omega
go_spec sequenceDecs.decodeSyncSimple.correct
end decgo
