import zstdgo.lemmast
import Bridge.Num
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace zstdgo
macro "t_num" : tactic => `(tactic| (
  simp only [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, UInt8.le_iff_toNat_le, len_int, conv8_i, Int64.reduceToInt, Go2Lean.natCast_eq_cast] at *
  try omega
  done))
attribute [local irreducible] packed meant only next in31 based each plain means upto rows full single good standard
theorem two_of {i : UInt8} (h : (i.toNat : Int) ≤ 2) (h0 : ¬ i = 0) (h1 : ¬ i = 1) : i = 2 := by
  have h0 : ¬ i.toNat = (0 : UInt8).toNat := fun e => h0 (UInt8.toNat_inj.1 e)
  have h1 : ¬ i.toNat = (1 : UInt8).toNat := fun e => h1 (UInt8.toNat_inj.1 e)
  have e0 : (0 : UInt8).toNat = 0 := rfl
  have e1 : (1 : UInt8).toNat = 1 := rfl
  have e2 : (2 : UInt8).toNat = 2 := rfl
  apply UInt8.toNat_inj.1; omega
theorem newDecSymbol.correct : newDecSymbol.spec := by
  intro n a s b
  vcgen [newDecSymbol]
  all_goals go_zeta
  all_goals exact packed_of
go_spec newDecSymbol.correct
theorem decSymbolValue.correct : decSymbolValue.spec := by
  intro c t
  vcgen [decSymbolValue]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible exact meant_of a!
    | t_num
go_spec decSymbolValue.correct
theorem fseDecoder.setRLE.correct : fseDecoder.setRLE.spec := by
  intro s r
  vcgen [fseDecoder.setRLE, decSymbol.addBits']
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact only_of a! a! a!
    | t_num
go_spec fseDecoder.setRLE.correct
theorem fseDecoder.rle.correct : fseDecoder.rle.spec := by
  intro s i v t
  vcgen [fseDecoder.rle]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible exact means_size a!
    | exact absurd (show none.isSome = true by assumption) (by simp)
    | (obtain ⟨h1, h2⟩ := (show _ = none → _ ∧ _ by assumption) (Option.not_isSome_iff_eq_none.1 (by assumption))
       with_reducible exact single_of a! h1 h2 a!)
go_spec fseDecoder.rle.correct
theorem fillBase.correct : fillBase.spec := by
  intro d b bits
  vcgen [fillBase]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible exact based_zero
    | with_reducible exact next_zero
    | (exfalso; apply (show ¬ bits.len = d.len by assumption); apply Int64.toInt_inj.1; t_num)
    | with_reducible exact each_of (i := i) a! (by t_num)
    | with_reducible exact (no_panic a! a! a! a! (by t_num)).elim
    | with_reducible exact based_succ a! a! (by t_num) a! a!
    | with_reducible exact next_succ a! a! a! (by t_num)
    | t_num
    | (have e := succ_int (i := i) (n := bits.data.size) a! (by t_num) bits.size_lt; t_num)
go_spec fillBase.correct
theorem literalLengthRows.correct : literalLengthRows.spec := by
  vcgen [literalLengthRows]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible exact plain_zero
    | exact in31_of rfl (by decide +kernel)
    | exact means_ll a! a! a! a! a! a! rfl
    | (simp only [Go2Lean.natCast_eq_cast, list_int, List.length_cons, List.length_nil] at *; t_num)
    | exact plain_succ (i := i) (n := 16) a! (by t_num) (by decide) a! (conv_nat (i := i) (n := 16) a! (by t_num) (by decide)) a!
    | t_num
    | (have e := succ_int (i := i) (n := 16) a! (by t_num) (by decide); t_num)
go_spec literalLengthRows.correct
theorem matchLengthRows.correct : matchLengthRows.spec := by
  vcgen [matchLengthRows]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible exact plain_zero
    | exact in31_of rfl (by decide +kernel)
    | exact means_ml a! a! a! a! a! a! rfl
    | (simp only [Go2Lean.natCast_eq_cast, list_int, List.length_cons, List.length_nil] at *; t_num)
    | exact plain_succ (i := i) (n := 32) a! (by t_num) (by decide) a! (conv_add3 (i := i) a! (by t_num)) a!
    | t_num
    | (have e := succ_int (i := i) (n := 32) a! (by t_num) (by decide); t_num)
go_spec matchLengthRows.correct
theorem offsetRows.correct : offsetRows.spec := by
  vcgen [offsetRows]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact in31_of rfl (by decide +kernel)
    | exact means_of' a! a! a! a! a! a! a! rfl
    | (simp only [Go2Lean.natCast_eq_cast, list_int, List.length_cons, List.length_nil] at *; t_num)
    | t_num
go_spec offsetRows.correct
theorem extRows.correct : extRows.spec := by
  intro i t
  vcgen [extRows]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals (try simp only [decide_eq_true_eq] at *)
  all_goals first
    | with_reducible assumption
    | with_reducible exact upto_zero
    | exact full_new
    | with_reducible exact rows_of (j := j) a! a! (by t_num)
    | with_reducible exact full_of a! a!
    | exact (no_less (j := j) a! a! (by t_num) a!).elim
    | with_reducible exact upto_succ (j := j) (n := t.data.size) a! a! (by t_num) t.size_lt a! (full_int a!) (by have := means_53 a!; t_num) a! a! a!
    | (have := full_int (x := ext) a!; have := means_53 (t := t) a!; t_num)
    | t_num
    | (have e := pred_int (j := j) a!; t_num)
    | (have e := succ_int (i := j) (n := t.data.size) a! (by t_num) t.size_lt; t_num)
go_spec extRows.correct
theorem meanings.correct : meanings.spec := by
  intro i
  vcgen [meanings]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | (obtain rfl := two_of (i := i) a! a! a!; with_reducible assumption)
go_spec meanings.correct
macro "t_pre" "[" l:term,* "]" : tactic => `(tactic| first
  | with_reducible assumption
  | exact congrArg Int.ofNat replicate_size
  | exact pre_valid (Eq.trans a! replicate_size) (norm_of (l := [$l,*]) replicate_size a! a! rfl (by decide)) rfl (by decide +kernel)
  | with_reducible exact (a! : _ → _ = none) (by decide)
  | (have e := (show _ ≤ (53 : Int) → _ = none by assumption) (by decide)
     first
     | exact ((show _ = none → (¬ _ = none ∧ _) ∧ _ by assumption) e).1.1
     | (refine pre_good a! e a! a! ?_ ?_
        · dsimp only; exact pre_valid (Eq.trans a! replicate_size) (norm_of (l := [$l,*]) replicate_size a! a! rfl (by decide)) rfl (by decide +kernel)
        · dsimp only; unfold known; decide)
     | exact pre_standard a! e (norm_of (l := [$l,*]) replicate_size a! a! rfl (by decide)) rfl ⟨rfl, by decide +kernel⟩
     | skip)
  | skip)
theorem predefined.correct : predefined.spec := by
  intro i ext
  vcgen [predefined]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  case vc6 | vc7 | vc8 | vc9 | vc10 | vc11 | vc12 | vc13 =>
    t_pre [4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1, -1, -1, -1, -1]
  case vc20 | vc21 | vc22 | vc23 | vc24 | vc25 | vc26 | vc27 =>
    t_pre [1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1]
  case vc34 | vc35 | vc36 | vc37 | vc38 | vc39 | vc40 | vc41 =>
    t_pre [1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1]
  all_goals first
    | (unfold equal; rfl)
    | exact absurd (two_of (i := i) a! a! a!) a!
end zstdgo
