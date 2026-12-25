import huffgo.lemmas
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace huffgo
open Zstd.Huff
macro "h_ptr" b:ident : tactic => `(tactic| (
  z_dead
  all_goals rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip))

/-- Comparisons of Go's integers, as numbers. -/
macro "h_num" : tactic => `(tactic| simp only [UInt8.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt8.reduceToNat, UInt64.reduceToNat, UInt8.toNat_ofNat, UInt64.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Go2Lean.natCast_eq_cast] at *)

theorem bitReaderShifted.fill.correct : bitReaderShifted.fill.spec := by
  intro b
  vcgen [bitReaderShifted.fill]
  all_goals go_zeta
  all_goals h_ptr b
  all_goals try have hb : within b b.«in» ∨ (b.off.toNat : Int) = 0 := by with_reducible assumption
  case vc4.some => right; h_num; omega
  case vc11.some =>
    have := in_len hb
    show (b.off - 4).toNat + 4 ≤ _
    h_num; rw [show (b.off - 4).toNat = _ from sub64 (k := 4) (by decide) (by omega)]; omega
  case vc21.some =>
    rcases hb with hb | hb
    · have := hb.2.bits; dsimp only at this
      h_num; right; rw [show (b.bitsRead - 32).toNat = _ from sub8 (k := 32) (by decide) (by omega)]; omega
    · h_num; omega
  case vc48.some v b _ _ _ _ _ _ =>
    subst_vars; simp only [Option.getD_some]
    h_num; rw [show (v.off - 1).toNat = _ from sub64 (k := 1) (by decide) (by omega)]; omega
  all_goals first
    | with_reducible assumption
    | exact (fill4 (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).1
    | exact (fill4 (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).2
    | exact fill_first (by with_reducible assumption) (by with_reducible assumption)
    | exact (show filling _ _ by with_reducible assumption).1
    | exact .inl (fill_last (by with_reducible assumption) (by with_reducible assumption)).1
    | exact (fill_last (by with_reducible assumption) (by with_reducible assumption)).2.1 (by with_reducible assumption)
    | exact ((fill_last (by with_reducible assumption) (by with_reducible assumption)).2.2 (by with_reducible assumption)).1
    | exact ((fill_last (by with_reducible assumption) (by with_reducible assumption)).2.2 (by with_reducible assumption)).2
    | exact fill1 (by with_reducible assumption) (by with_reducible assumption) (fill_index (by with_reducible assumption) (by with_reducible assumption) hb).1
    | (have := fill_index (by with_reducible assumption) (by with_reducible assumption) hb; h_num; omega)
    | (h_num; omega)
go_spec bitReaderShifted.fill.correct

theorem highBit32.correct : highBit32.spec := by
  intro v
  vcgen [highBit32, Go2Lean.Bits.Len32]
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
go_spec highBit32.correct

theorem bitReaderShifted.remaining.correct : bitReaderShifted.remaining.spec := by
  intro b
  vcgen [bitReaderShifted.remaining]
  all_goals go_zeta
  all_goals h_ptr b
  show UInt64.toNat _ = _
  rw [UInt64.toNat_add, UInt64.toNat_mul, conv8_64, UInt8.toNat_sub]
  have := b.bitsRead.toNat_lt
  simp only [UInt8.reduceToNat, UInt64.reduceToNat, UInt8.toNat_ofNat, UInt64.toNat_ofNat, Nat.reduceMod, Nat.reducePow]; omega
go_spec bitReaderShifted.remaining.correct

theorem bitReaderShifted.canUseAsm.correct : bitReaderShifted.canUseAsm.spec := by
  intro b
  vcgen [bitReaderShifted.canUseAsm]
  all_goals go_zeta
  all_goals h_ptr b
  rw [decide_eq_true_iff]; h_num; omega
go_spec bitReaderShifted.canUseAsm.correct

theorem bitReaderShifted.advance.correct : bitReaderShifted.advance.spec := by
  intro b n
  vcgen [bitReaderShifted.advance]
  all_goals go_zeta
  all_goals h_ptr b
  refine ⟨rfl, rfl, rfl, fun q => ?_⟩
  have e : (n &&& 63).toNat = n.toNat := by rw [and63]; omega
  dsimp only; rw [e, ite_eq_left q, shl _ _ q]
go_spec bitReaderShifted.advance.correct

theorem bitReaderShifted.peekBitsFast.correct : bitReaderShifted.peekBitsFast.spec := by
  intro b n
  vcgen [bitReaderShifted.peekBitsFast]
  all_goals go_zeta
  all_goals h_ptr b
  intro h1 h2
  have e : (64 - n &&& 63).toNat = 64 - n.toNat := by
    rw [and63, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact Nat.le_trans h2 (by decide))]
    show (64 - n.toNat) % 64 = _; omega
  rw [e, ite_eq_left (by omega), conv64_16, shr _ _ (by omega), Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  refine Nat.lt_of_lt_of_le b.value.toNat_lt ?_
  rw [show 65536 = 2 ^ 16 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
go_spec bitReaderShifted.peekBitsFast.correct

theorem window {b : bitReaderShifted} {k : Nat} {x : UInt64} (hk : 0 < k ∧ k ≤ 8) (h : within b b.«in») (h1 : b.off.toNat - k + 8 ≤ b.«in».data.size) (h8 : k ≤ b.off.toNat)
    (hx : loaded64 b.«in» (b.off - UInt64.ofNat k) x) (n : UInt8) (hn : n.toNat = 0) : full { «in» := b.«in», off := b.off - UInt64.ofNat k, value := x, bitsRead := n } b.«in» := by
  have s64 := sub64 (a := b.off) (k := k) (by omega) h8
  have hx : _ = _ := hx
  rw [s64] at hx
  refine ⟨rfl, ?_⟩
  dsimp only; rw [s64, hn]
  exact Rd.Ok.window (by simpa using h1) hx
theorem bitReaderShifted.fillFastStart.correct : bitReaderShifted.fillFastStart.spec := by
  intro b
  vcgen [bitReaderShifted.fillFastStart]
  all_goals go_zeta
  all_goals h_ptr b
  all_goals
    have hw : within b b.«in» := by assumption
    have hs := in_len (.inl hw)
    simp only [Go2Lean.natCast_eq_cast] at *
    have s64 := sub64 (a := b.off) (k := 8) (by decide) (by omega)
  · show (b.off - 8).toNat + 8 ≤ _
    rw [show (b.off - 8).toNat = _ from s64]; omega
  · have := window (k := 8) (by decide) hw (by omega) (by omega) (by assumption) 0 rfl
    exact ⟨this.1, this.2.toOk⟩
  · rw [show (b.off - 8).toNat = _ from s64]; omega
go_spec bitReaderShifted.fillFastStart.correct

theorem bitReaderShifted.prepareForAsm.correct : bitReaderShifted.prepareForAsm.spec := by
  intro b
  vcgen [bitReaderShifted.prepareForAsm]
  all_goals go_zeta
  all_goals h_ptr b
  all_goals
    have hw : within b b.«in» := by assumption
    have hi : b.off.toNat + 8 ≤ b.«in».data.size := by assumption
    h_num
  case vc16.some => exact ⟨hw.1, hw.2, by simpa using hi, by dsimp only; omega⟩
  all_goals
    have s64 := sub64 (a := b.off) (k := 1) (by decide) (by omega)
    have s8 : (b.bitsRead - 8).toNat = _ := sub8 (a := b.bitsRead) (k := 8) (by decide) (by omega)
  · show (b.off - 1).toNat + 8 ≤ _
    rw [show (b.off - 1).toNat = _ from s64]; omega
  · exact window (k := 1) (by decide) hw (by omega) (by omega) (by assumption) _ (by omega)
  · show Rd.at _ = Rd.at _
    simp only [Rd.at, s8, show (b.off - 1).toNat = _ from s64]; omega
go_spec bitReaderShifted.prepareForAsm.correct

theorem left_eq {b : bitReaderShifted} {n : UInt64} (h : left b n) : n.toNat = (8 * b.off.toNat + (320 - b.bitsRead.toNat) % 256) % 2 ^ 64 := h
theorem done_eq {b : bitReaderShifted} (h : done' b) : (8 * b.off.toNat + (320 - b.bitsRead.toNat) % 256) % 2 ^ 64 = 0 ∧ b.bitsRead.toNat ≤ 64 := h
theorem bitReaderShifted.close.correct : bitReaderShifted.close.spec := by
  intro b
  vcgen [bitReaderShifted.close]
  all_goals go_zeta
  all_goals h_ptr b
  case vc3.some hl _ => have hd := done_eq (by assumption); have hl := left_eq hl; dsimp only at hl; h_num; omega
  case vc6.some => have hd := done_eq (by assumption); h_num; omega
  case vc8.some => have hl := left_eq (by assumption); dsimp only at hl; h_num; exact ⟨by omega, by omega⟩
go_spec bitReaderShifted.close.correct

theorem bitReaderShifted.init.correct : bitReaderShifted.init.spec := by
  intro b s
  vcgen [bitReaderShifted.init]
  all_goals go_zeta
  all_goals h_ptr b
  all_goals simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, len_int, show (1 : Int64).toInt = 1 from rfl, show (8 : Int64).toInt = 8 from rfl] at *
  case vc5.some => exact last_none (by omega)
  all_goals have hs : 0 < s.data.size := by omega
  all_goals first | (rw [last_index hs]; omega) | skip
  case vc14.some =>
    show List.getLastD _ _ = _
    rw [last_of hs]
    have e : (s.len - 1).toInt.toNat = s.data.size - 1 := by rw [last_index hs]; omega
    simp_all
  case vc18.some => exact within_new s
  case vc19.some => rw [conv_len]; omega
  all_goals first | with_reducible assumption | skip
  all_goals first
    | exact byte_ne (by with_reducible assumption)
    | exact byte_lt _
    | exact not_bad hs (by with_reducible assumption)
    | exact .inl (within_new s)
    | exact .inl (filled_one (by with_reducible assumption)).1
    | exact (started_long (by omega) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).1
    | exact (started_long (by omega) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).2
    | exact (started_short hs (by omega) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).1
    | exact (started_short hs (by omega) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).2
    | skip
go_spec bitReaderShifted.init.correct
end huffgo
