import fsego.lemmasn
/-! fse's `readNCount`. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fsego
open zstdgo (use_moved use_nb use_size use_short use_low use_high use_high' use_halve use_run run_succ ret_none ret_some use_word use_got1 use_got2 use_got3 use_trans use_same)
theorem byteReader.advance.correct : byteReader.advance.spec := by
  intro b n
  vcgen [byteReader.advance]
  all_goals try unfold moved zstdgo.moved
  all_goals try go_auto
  all_goals first | (rename_i h; cases h; rfl) | exact (rfl : _ = _)
go_spec byteReader.advance.correct
theorem byteReader.remain.correct : byteReader.remain.spec := by
  intro b
  go_verify [byteReader.remain]
go_spec byteReader.remain.correct
theorem word_bytes {b : byteReader} {c d : Slice UInt8} (h0 : 0 ≤ b.off.toInt) (h4 : 4 ≤ (b.b.data.size : Int) - b.off.toInt)
    (hc : (c.data.size : Int) = Int64.toInt b.b.len - b.off.toInt ∧ ∀ k : Nat, k < c.data.size → c.data[k]! = b.b.data[b.off.toInt.toNat + k]!)
    (hd : (d.data.size : Int) = Int64.toInt 4 - Int64.toInt 0 ∧ ∀ k : Nat, k < d.data.size → d.data[k]! = c.data[(Int64.toInt 0).toNat + k]!) :
    word b.b b.off ((conv d.data[(Int64.toInt 0).toNat]! : UInt32) ||| (conv d.data[(Int64.toInt 1).toNat]! : UInt32) <<< 8 ||| (conv d.data[(Int64.toInt 2).toNat]! : UInt32) <<< 16 |||
      (conv d.data[(Int64.toInt 3).toNat]! : UInt32) <<< 24) :=
  zstdgo.word_bytes (b := ⟨b.b, b.off⟩) h0 h4 (Int.ofNat_lt.2 b.b.size_lt) hc hd
theorem byteReader.Uint32.correct : byteReader.Uint32.spec := by
  intro b
  vcgen [byteReader.Uint32]
  all_goals try go_auto
  all_goals
    obtain ⟨⟨h1, h2⟩, h3⟩ := ‹(_ ∧ _ ≤ _) ∧ _ ≤ _›
    exact word_bytes h1 h3 (by assumption) (by assumption)
go_spec byteReader.Uint32.correct
theorem index_in {a : Slice Int16} (h : (a.data.size : Int) = 256) (c : UInt16) : (conv (c &&& 255) : Int64).toInt < a.data.size := by rw [zstdgo.index_ff]; omega
macro "n_facts" : tactic => `(tactic| (
  z_ands; z_same; z_use use_same
  z_init; z_use run_succ; z_ands; z_use use_run; z_ands; z_use use_left; z_ands; z_use use_left; z_ands
  z_use use_nb; z_use use_gap; (try simp (disch := omega) only [zstdgo.sub_gap])
  z_use spins_le; z_use use_ones
  (try simp (disch := omega) only [off_add, bmod_of_range, bmod_of_range', decide_eq_true_eq, Int.not_le] at *)
  (try simp only [UInt64.toNat_add, zstdgo.and7, UInt64.reduceToNat, Nat.reducePow] at *)
  z_use use_short; z_got; z_use use_low; z_use use_high; z_use use_high'; z_use use_step; z_ands; z_use use_halve; z_ands))
macro "n_input" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact (rfl : _ = _)
  | with_reducible exact zstdgo.same_refl
  | with_reducible exact zstdgo.same_trans (by assumption) (by assumption)
  | with_reducible exact zstdgo.window_start (by assumption)
  | with_reducible exact apart_refl
  | with_reducible exact apart_refl.log
  | with_reducible exact apart.log (by assumption)
  | with_reducible exact apart.len (by assumption)
  | with_reducible exact apart.nums (by assumption)
  | (with_reducible refine zstdgo.of_win (k := ?wk) ?ww ?_; case ww => z_win
     all_goals z_side)
  | (with_reducible refine held_number (by assumption) ?_ ?_ (k := ?qk) (b := ?qb) (buf2 := ?qbuf) (off := ?qoff) ?qw ?_ ?_ ?_ (by assumption : zstdgo.Got _ _ _ _) ?_ ?_ ?_ ?_ (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; case qw => z_win
     all_goals z_side)
  | (with_reducible refine held_start (by assumption) ?_ ?_ rfl ?_ <;> z_side)
  | (with_reducible refine held_zero (by assumption) ?_ (by assumption) ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine held_ones (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine held_three (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine held_last (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine held_moved (by assumption) ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine held_valid (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine held_read (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine few_over (by assumption) ?_; z_side)
  | (with_reducible refine few_long (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine few_last (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (have := start_le (by assumption); omega)
  | (with_reducible refine few_one (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine few_bits (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_⟩ <;> z_side)
  | (with_reducible exact absurd (held_log (by assumption) (by z_side) (by z_side) (by omega)) (by assumption))
  | (with_reducible refine few_sum (by assumption) ?_ ?_ <;> z_side)
  | with_reducible exact spins_start (.inr rfl)
  | (with_reducible refine spins_next (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | with_reducible exact (by assumption : _ ∧ _ → few _ _) ⟨by assumption, by assumption⟩
  | (with_reducible refine ones_less ?_ ?_ <;> z_side)
  | (with_reducible refine (spins_stay (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_).1 <;> z_side))
macro "n_close" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible assumption
    | n_input
    | (with_reducible refine zstdgo.run_refl ?_ ?_ ?_ ?_ ?_ <;> z_atom)
    | (with_reducible refine room_left ?_ ?_ <;> omega)
    | (with_reducible apply Or.inr; (repeat' with_reducible apply And.intro) <;> z_atom)
    | (with_reducible apply Or.inl; omega)
    | z_atom
    | (intro h; cases h; done)
    | (intro h; exact absurd h (by assumption))
    | (intro _; z_atom)
    | skip))
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.readNCount.correct : Scratch.readNCount.spec := by
  intro s b
  vcgen +jp [Scratch.readNCount]
  z_all
    z_dead
    all_goals go_zeta
    all_goals z_dead
    all_goals z_ptr
    all_goals z_past taken
    all_goals (try unfold taken at *)
    all_goals z_ands
    all_goals z_join
    all_goals z_one
      try subst_vars
      all_goals z_ptr
      all_goals z_ret
      all_goals first
        | z_easy
        | (with_reducible exact index_in (by assumption) _)
        | (all_goals z_bits
           all_goals (try simp only [eq_same, moved_is, width_is, word_is, window_is, run_is] at *)
           all_goals z_use use_moved
           all_goals z_use use_low6
           all_goals z_num
           all_goals (try simp only [true_dec, false_dec] at *)
           all_goals (try simp (disch := omega) only [off_add] at *)
           all_goals (try simp only [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow, Int.not_le] at *)
           all_goals n_facts
           all_goals z_vars
           all_goals try subst_vars
           all_goals (z_use use_word; z_got; z_use use_low; z_use use_high; z_use use_high'; z_use use_room; z_use use_step; z_ands; z_use use_halve; z_ands)
           all_goals first | exact absurd True.intro (by with_reducible assumption) | (exfalso; z_noors; omega) | n_close)
go_spec Scratch.readNCount.correct
end fsego
