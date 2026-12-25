import encgo.lemmasd
import Bridge.Tac
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
local macro "a!" : term => `((by with_reducible assumption))
macro "c_num" : tactic => `(tactic| (
  simp only [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int16.lt_iff_toInt_lt, Int16.le_iff_toInt_le, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, len_int, conv8_i, conv16_i, conv32_i, conv32_8, conv16i_i, Int64.reduceToInt, Int16.reduceToInt,
    UInt32.reduceToNat, UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow, shr32, same_size, UInt16.pred_nat, Go2Lean.natCast_eq_cast] at *
  try omega
  done))
theorem highBit.correct : highBit.spec := by
  intro v
  vcgen [highBit, Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | (exfalso; c_num)
    | with_reducible exact log_low a! a!
    | with_reducible exact log_high (UInt32.not_le.1 a!) a!
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; rw [Go2Lean.Bits.len8tab.size_eq]; decide)
go_spec highBit.correct
theorem tableStep.correct : tableStep.spec := by
  intro t
  vcgen [tableStep]
  all_goals go_zeta
  all_goals z_ptr
  first | exact steps_of a! | skip
go_spec tableStep.correct
theorem head.correct : head.spec := by
  intro a n
  vcgen [head]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | c_num
    | (intro k hk; have := (show ∀ k : Nat, k < _ → _ = _ by assumption) k hk; rw [this]; congr 1; exact Nat.zero_add k)
go_spec head.correct
theorem fseEncoder.allocCtable.correct : fseEncoder.allocCtable.spec := by
  intro s
  vcgen [fseEncoder.allocCtable]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact ⟨rfl, rfl, rfl⟩
    | (rw [shift_int a!]; exact Int.natCast_nonneg _)
    | decide
    | (rename_i hs _ _ _ _ _; exact sized_of a! a! a! a!)
go_spec fseEncoder.allocCtable.correct

open Lean Elab Tactic Meta in
/-- Take apart each `a ∨ b`, `∃ x, p` and `a ∧ b` of the context. -/
elab "z_split" : tactic => do
  for _ in [0:300] do
    let mut done := true
    for g in ← getGoals do
      let h ← g.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Exists 2 then return some d.fvarId
        return none
      if let some h := h then
        done := false
        let r ← g.cases h
        let gs := (← getGoals).filter (· != g)
        setGoals (r.toList.map (·.mvarId) ++ gs)
    if done then return

open Lean Elab Tactic Meta in
/-- `z_get c h` gives the name `h` to the first hypothesis that `c` makes. -/
elab "z_get " c:ident n:ident : tactic => do
  let cn ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
  let f ← withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isAppOf cn then return d.fvarId
    throwError "z_get: no {cn}"
  liftMetaTactic fun g => return [← g.rename f n.getId]

open Lean Elab Tactic Meta in
/-- `z_add t` adds `t h` for each hypothesis `h` that `t` takes. -/
elab "z_add " t:term : tactic => withMainContext do
  let mut new := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let s ← saveState
    try
      let f ← elabTerm t none
      let e ← mkAppM' f #[d.toExpr]
      let ty ← instantiateMVars (← inferType e)
      if ty.hasExprMVar then s.restore else new := new.push (← instantiateMVars e, ty)
    catch _ => s.restore
  for (e, ty) in new do
    liftMetaTactic fun g => do
      let g ← g.assert `h ty e
      return [(← g.intro1).2]
macro "b_facts" : tactic => `(tactic| (
  z_get valid hv
  z_add (valid_same hv)
  z_add @valid.nums
  z_add @same.nums
  z_add @pow_le
  z_add @sized.size
  z_add @sums.size
  z_add @placed.size
  z_ands))
attribute [local irreducible] valid same sized encodes sums lows going gone free rest spread placed filed entries begins logOf steps
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem fseEncoder.buildCTable.correct : fseEncoder.buildCTable.spec := by
  intro s
  vcgen +jp [fseEncoder.buildCTable]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_one
    all_goals z_dead
    all_goals z_ptr
    all_goals (try subst_vars)
    all_goals (try dsimp only at *)
    all_goals try
      z_or fseEncoder.symbolLen o
      obtain ⟨m1, m2, m3, m4⟩ := mid_of a! o a! a! a! a! a! a! a! a! a!
      clear o
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | with_reducible exact same_ct a!
      | with_reducible exact same_zero a!
      | with_reducible exact sized_zero a!
      | with_reducible exact sized_symbol a! a!
      | with_reducible exact sized_state a! a!
      | with_reducible exact sized_tt a! (Eq.trans a! a!)
      | with_reducible exact sums_start (Eq.trans a! same_size) a!
      | with_reducible exact lows_start a! a! a!
      | with_reducible exact going_start (valid_same a! a!) a!
      | with_reducible exact free_start
      | with_reducible exact entries_start
      | with_reducible exact filed_tt a!
      | with_reducible exact spread_state a!
      | with_reducible exact (table_of a! a! a! a! a! a! a! a! a!).2
      | with_reducible exact placed_begin a! a! a! a! a! a!
      | with_reducible exact filed_end a! a! a! a! a! a! a!
      | with_reducible exact skip_of a! a! a! a! a! a! a! a! a!
      | with_reducible exact one_of a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact more_of a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact placed_next a! a! (table_of a! a! a! a! a! a! a! a! a!).2 a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact (next_of a! a! a! a! a! a! a! a! a! a! a! a!).1
      | with_reducible exact (next_of a! a! a! a! a! a! a! a! a! a! a! a!).2
      | with_reducible exact pos_lt a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact put_of a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact (end_of a! a! a! a! a! (same_ct a!) a! a! a! a! a!).1
      | with_reducible exact (end_of a! a! a! a! a! (same_ct a!) a! a! a! a! a!).2
      | with_reducible exact (on_of a! a! a! a! a! (same_ct a!) a! a! a! a! a! a!).1
      | with_reducible exact (on_of a! a! a! a! a! (same_ct a!) a! a! a! a! a! a!).2
      | with_reducible exact (loop_low a! a! a! a! a! a! a! a! a! a! a! a! a! a!).1
      | with_reducible exact (loop_low a! a! a! a! a! a! a! a! a! a! a! a! a! a!).2
      | with_reducible exact (loop_other a! a! a! a! a! a! a! a! a! a! a! a!).1
      | with_reducible exact (loop_other a! a! a! a! a! a! a! a! a! a! a! a!).2
      | with_reducible exact loop_high a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact last_high a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact done_of a! a! a! a! a! a! a! a! a!
      | with_reducible exact absurd (total_of a! a! a! a! a! a! a! a!) a!
      | with_reducible exact absurd (check_of a! a! a!) a!
      | with_reducible exact absurd (table_of a! a! a! a! a! a! a! a! a!).1 a!
      | with_reducible exact (zero_of a! a! a! a! a! a!).1
      | with_reducible exact (zero_of a! a! a! a! a! a!).2.1
      | with_reducible exact (zero_of a! a! a! a! a! a!).2.2.1
      | with_reducible exact (zero_of a! a! a! a! a! a!).2.2.2.1
      | with_reducible exact (zero_of a! a! a! a! a! a!).2.2.2.2
      | (exact Or.inr rfl)
      | with_reducible exact ts_le a!
      | with_reducible exact (high_lt a! a! a! a! a! a! a! a!).1
      | with_reducible exact (high_lt a! a! a! a! a! a! a! a!).2
      | (have r := count_of a! a! a! a! a! a! a! a!; obtain ⟨r1, r2, r3⟩ := r; first | exact r1 | exact Or.inl r2 | exact r3)
      | (intro e
         z_or fseEncoder.symbolLen o
         rcases o with ⟨-, _, _, -, _, -, _, -, h, -⟩ | ⟨-, _, _, -, h, -⟩ <;> rw [e] at h <;> cases h)
      | skip
    all_goals (try (have r := place_idx' a! a! (table_of a! a! a! a! a! a! a! a! a!).2 a! a! a! a! a! a!))
    all_goals b_facts
    all_goals z_add @next_lt
    all_goals first
      | c_num
      | (simp only [next16] at *; c_num)
      | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; c_num)
      | skip
end encgo
