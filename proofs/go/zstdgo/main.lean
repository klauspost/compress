import zstdgo.count
open Go2Lean Std.WP
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace zstdgo

macro "z_facts" : tactic => `(tactic| (
  z_ors; z_ands; z_same; z_use use_same
  z_init; z_use run_succ; z_ands; z_use use_run; z_ands; z_use use_left; z_ands; z_use use_left; z_ands
  z_use use_nb; z_use use_size; z_use use_gap; (try simp (disch := omega) only [sub_gap])
  z_use use_short; z_got; z_use use_low; z_use use_high; z_use use_high'; z_use use_step; z_ands; z_use use_halve; z_ands))
open Lean Elab Tactic in
/-- An error, with the reason in what the reader knows. -/
elab "z_refused" : tactic => withEach ``follows fun h => do evalTactic (← `(tactic| first
  | (with_reducible refine refused_of $h (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine refused_more $h (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible exact absurd (total_eq $h (by assumption)) (by assumption))))
macro "z_input" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact (rfl : _ = _)
  | with_reducible exact same_refl
  | with_reducible exact same_trans (by assumption) (by assumption)
  | with_reducible exact window_start (by assumption)
  | (with_reducible refine of_win (k := ?wk) ?ww ?_; case ww => z_win
     all_goals z_side)
  | (with_reducible refine follows_start' (by assumption) (by assumption) ?_ rfl; z_side)
  | (with_reducible refine follows_zero (by assumption) ?_ (by assumption) ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_ones (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_three (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_last (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_number (by assumption) ?_ ?_ (k := ?qk) (b := ?qb) (buf2 := ?qbuf) (off := ?qoff) ?qw ?_ ?_ ?_ (by assumption : Got _ _ _ _) ?_ ?_ ?_ ?_ (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; case qw => z_win
     all_goals z_side)
  | (with_reducible refine follows_moved (by assumption) ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine read_of (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | with_reducible exact refused_imp (by assumption) (by assumption)
  | (with_reducible refine refused_log' (by assumption) ?_ ?_ (by assumption) <;> z_side)
  | z_refused)
/-- What the copy says about an input of less than 4 bytes. -/
macro "z_short" : tactic => `(tactic| (
  have hc := copy_is (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
  first
    | exact refused_short hc ((by with_reducible assumption : ¬ _ = none → refused _ _ _) (by with_reducible assumption)) (by omega)
    | exact refused_past hc (by with_reducible assumption) (by omega) (by with_reducible assumption) (by with_reducible assumption) (by omega)
    | exact read_short hc (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by omega) (by omega) (by omega)))
macro "z_close" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible assumption
    | z_input
    | (refine run_refl ?_ ?_ ?_ ?_ ?_ <;> z_atom)
    | (with_reducible apply Or.inr; (repeat' with_reducible apply And.intro) <;> z_atom)
    | (with_reducible refine known_of ?_ ?_ <;> omega)
    | with_reducible exact allowed_start (by assumption) (by assumption) (by assumption)
    | (with_reducible apply Or.inl; omega)
    | z_atom
    | (intro h; cases h; done)
    | (intro h; exact absurd h (by assumption))
    | (intro _; z_atom)
    | skip))

set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
/-- By induction on the measure: for less than 4 bytes, `readNCount` calls itself once, on a copy of 4 bytes. -/
theorem fseDecoder.readNCount.correct_below (bound : Nat) : fseDecoder.readNCount.specBelow bound := by
  induction bound with
  | zero => intros; omega
  | succ bound ih =>
    intro s b t below
    rw [fseDecoder.readNCount]
    vcgen +jp [ih]
    z_all
      z_dead
      all_goals go_zeta
      all_goals z_dead
      all_goals z_past taken
      all_goals z_ptr
      all_goals (try unfold taken at *)
      all_goals z_ands
      all_goals z_join
      all_goals z_one
        try subst_vars
        all_goals z_ptr
        all_goals z_ret
        all_goals first
          | z_easy
          | (z_copy
             z_num
             z_use use_moved; z_use Bridge.conv_i64; z_ands
             first | z_short | with_reducible assumption | ((try simp only [zeros_size] at *); first | with_reducible assumption | (z_noors; omega)))
          | (z_bits
             z_use use_moved
             have hT := maxSymbol_le t (by omega)
             z_num
             all_goals z_use use_long
             all_goals z_facts
             all_goals z_vars
             all_goals try subst_vars
             all_goals z_count
             all_goals first | exact absurd True.intro (by with_reducible assumption) | (exfalso; z_noors; omega) | z_close)

theorem fseDecoder.readNCount.correct : fseDecoder.readNCount.spec := fun s b t =>
  fseDecoder.readNCount.correct_below (fseDecoder.readNCount.measure s b t + 1) s b t (Nat.lt_succ_self _)
go_spec fseDecoder.readNCount.correct
end zstdgo
