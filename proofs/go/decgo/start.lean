import decgo.decgo_gen
import Bridge.Tac
import Bridge.Num
import Bridge.HuffLoop
import Bridge.StartFacts
import decgo.lemmasi
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace decgo
local macro "a!" : term => `((by with_reducible assumption))
macro "s_ptr" b:ident : tactic => `(tactic| (
  z_dead
  all_goals rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip))
macro "s_num" : tactic => `(tactic| simp only [UInt8.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt8.reduceToNat, UInt64.reduceToNat, UInt8.toNat_ofNat, UInt64.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Go2Lean.natCast_eq_cast,
  Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, len_int, Int64.reduceToInt] at *)

theorem len8 : ∀ i : Fin 256, i.val ≠ 0 → (conv ((0 : Int64) + conv (Go2Lean.Bits.len8tab.data[i.val]!) - 1) : UInt32).toNat = Nat.log2 i.val := by decide +kernel
theorem highBits.correct : highBits.spec := by
  intro v
  vcgen [highBits, Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals simp only [Go2Lean.natCast_eq_cast, UInt32.le_iff_toNat_le, UInt32.reduceToNat, UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow] at *
  all_goals first | (exfalso; omega) | skip
  · rw [idx32 (by omega)]; omega
  · rw [idx32 (by omega), Go2Lean.Bits.len8tab.size_eq]; omega
  · have e := idx32 (v := v) (by omega)
    show UInt32.toNat _ = _
    rw [e, Int.toNat_natCast]; exact len8 ⟨v.toNat, by omega⟩ (by dsimp only; omega)
go_spec highBits.correct

theorem holds_log {d : fseDecoder} (h : holds d) : d.actualTableLog.toNat ≤ 9 := h.2
theorem holds_size {d : fseDecoder} (h : holds d) : d.dt.data.size = 512 := h.1
attribute [local irreducible] reads begins empty loaded32 loaded64 first64 filled filling shifted got words began begun firsts holds goodLL goodOF goodML decgo.offsets far started good
theorem clone.correct : clone.spec := by
  intro b
  vcgen [clone]
  all_goals go_zeta
  all_goals s_ptr b
go_spec clone.correct

theorem table.correct : table.spec := by
  intro d n
  vcgen [table]
  all_goals go_zeta
  all_goals s_ptr d
  all_goals have hd : holds d := by assumption
  all_goals have hs := holds_size hd
  all_goals have z : Int64.toInt 0 = 0 := rfl
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals first | omega | skip
  exact firsts_of (by omega) (by omega) (by assumption)
go_spec table.correct

theorem bitReader.get32BitsFast.correct : bitReader.get32BitsFast.spec := by
  intro b n
  vcgen [bitReader.get32BitsFast]
  all_goals go_zeta
  all_goals s_ptr b
  exact shifted_of a! a!
go_spec bitReader.get32BitsFast.correct

theorem bitReader.getBits.correct : bitReader.getBits.spec := by
  intro b n
  vcgen [bitReader.getBits]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | with_reducible exact got_zero a!
    | with_reducible exact got_of a! a! a!
    | exact Int.ofNat_le.2 (Nat.pos_of_ne_zero fun e => (show ¬ n = 0 by assumption) (UInt8.toNat_inj.1 e))
go_spec bitReader.getBits.correct

theorem bitReader.fillFastStart.correct : bitReader.fillFastStart.spec := by
  intro b
  vcgen [bitReader.fillFastStart]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals have e : (b.cursor - 8).toInt = _ := (cur_sub (x := b.cursor) (k := 8) (by decide) (by omega)).1
  all_goals first
    | with_reducible exact first_of a! a! a!
    | (rw [e]; (try simp only [Go2Lean.natCast_eq_cast] at *); omega)
go_spec bitReader.fillFastStart.correct

theorem bitReader.fill.correct : bitReader.fill.spec := by
  intro b
  vcgen [bitReader.fill]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals simp only [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, show Int64.toInt 4 = 4 from rfl, show Int64.toInt 0 = 0 from rfl, Go2Lean.natCast_eq_cast] at *
  all_goals first
    | with_reducible assumption
    | with_reducible exact filled_self a! a!
    | with_reducible exact filled_four a! a! a! a!
    | with_reducible exact filling_first a! a! a!
    | with_reducible exact filling_next a! a! a!
    | with_reducible exact filling_last a! a! a!
    | (have e : (b.cursor - 4).toInt = _ := (cur_sub (x := b.cursor) (k := 4) (by decide) (by omega)).1; rw [e]; omega)
    | skip
  all_goals try
    have e := (cur_sub (x := v.cursor) (k := 1) (by decide) (by omega)).1
    have e : (v.cursor - 1).toInt = _ := e
    dsimp only [Option.getD_some] at *
    omega
go_spec bitReader.fill.correct

theorem bitReader.init.correct : bitReader.init.spec := by
  intro b s
  vcgen [bitReader.init]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals simp only [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, len_int, show Int64.toInt 1 = 1 from rfl, show Int64.toInt 8 = 8 from rfl, Go2Lean.natCast_eq_cast] at *
  all_goals first
    | with_reducible assumption
    | with_reducible exact empty_of a!
    | with_reducible exact empty_last a! a!
    | with_reducible exact byte_ne a!
    | with_reducible exact byte_lt _
    | with_reducible exact begins_long a! a! a! a!
    | with_reducible exact begins_short a! a! a! a! a! a!
    | with_reducible exact reads_new _
    | with_reducible exact filled_reads a!
    | (rw [last_idx a!]; omega)
    | omega
    | skip
go_spec bitReader.init.correct

theorem fseState.init.correct : fseState.init.spec := by
  intro s b n dt
  vcgen [fseState.init]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | with_reducible exact words_log a!
    | with_reducible exact filled_reads a!
    | with_reducible exact (got_index a! a!).1
    | with_reducible exact (got_index a! a!).2
    | with_reducible exact began_of a! a! a! a! a!
    | with_reducible exact (reads_cur a!).1
    | with_reducible exact (reads_cur a!).2
    | skip
go_spec fseState.init.correct
theorem sequenceDec.init.correct : sequenceDec.init.spec := by
  intro s b
  vcgen [sequenceDec.init]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals (try simp only [Option.isNone_iff_eq_none] at *)
  all_goals first
    | with_reducible assumption
    | with_reducible exact (shl_le (log_of a! a! a!)).1
    | with_reducible exact (shl_le (log_of a! a! a!)).2
    | with_reducible exact words_of' a! a! a! a! a!
    | with_reducible exact begun_of' a! a! a! a! a! a!
    | with_reducible exact (a! : ¬ _ = none → holds _) a!
    | skip
go_spec sequenceDec.init.correct

theorem sequenceDecs.initialize.correct : sequenceDecs.«initialize».spec := by
  intro s b h out oc
  vcgen [sequenceDecs.«initialize»]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals (try simp only [Option.not_isSome_iff_eq_none] at *)
  all_goals (try subst_vars)
  all_goals (try simp only [true_implies, not_true_eq_false, false_implies] at *)
  all_goals z_ands
  all_goals first
    | with_reducible assumption
    | with_reducible exact holds_ll ((a! : ¬ _ = none → goodLL _) a!)
    | with_reducible exact holds_of ((a! : ¬ _ = none → goodOF _) a!)
    | with_reducible exact holds_ml ((a! : ¬ _ = none → goodML _) a!)
    | with_reducible exact (initialized a! a! a! a! a! a! a! a! a! a! a! a! a! a! _ rfl).1
    | with_reducible exact (initialized a! a! a! a! a! a! a! a! a! a! a! a! a! a! _ rfl).2
    | with_reducible exact reads_ll a! a! a!
    | with_reducible exact reads_of a! a! a!
    | with_reducible exact used_ll a! a! a! a!
    | with_reducible exact used_of a! a! a! a! a! a! a!
    | with_reducible exact .inl (.inl (failed a! a!))
    | with_reducible exact .inl (.inr (failed a! a!))
    | with_reducible exact .inr (failed a! a!)
    | exact Int.le_trans a! (by decide)
    | skip
end decgo
