import streamgo.lemmasx
import Bridge.Tac
/-! huff0's `compress1xDo` writes a stream that a decoder turns back into its input. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace streamgo
macro "s_go" : tactic => `(tactic| (
  z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *))
macro "s_ptr" b:ident : tactic => `(tactic| (
  z_dead
  all_goals go_zeta
  all_goals rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *))
local macro "a!" : term => `((by with_reducible assumption))
/-- fse's `bitWriter` and huff0's are the same only when their definitions are opened. -/
local macro "b!" : term => `((by assumption))
theorem full.correct : full.spec := by
  intro c
  vcgen [full]
  all_goals s_go
  all_goals (have l := full_room a!)
  · omega
  · omega
  · exact full_of a! a! a! a!
go_spec full.correct
theorem grow.correct : grow.spec := by
  intro o p n
  vcgen [grow]
  all_goals s_go
  all_goals (have z : Int64.toInt 0 = 0 := rfl)
  all_goals first
    | exact grow_of a! a! a! a! a! a!
    | omega
go_spec grow.correct
theorem bitState.flush.correct : bitState.flush.spec := by
  intro s b
  vcgen [bitState.flush]
  all_goals s_go
  · assumption
  · assumption
  · exact (flush_of a! a! a! a! a! a!).1
  · exact (flush_of a! a! a! a! a! a!).2.1
  · exact (flush_of a! a! a! a! a! a!).2.2.1
  · exact (flush_of a! a! a! a! a! a!).2.2.2
go_spec bitState.flush.correct
theorem bitState.add.correct : bitState.add.spec := by
  intro s v n
  vcgen [bitState.add]
  all_goals s_go
  · exact (add_of a! a! a! a!).1
  · exact (add_of a! a! a! a!).2
go_spec bitState.add.correct
theorem fourSymbols.correct : fourSymbols.spec := by
  intro a b c d
  vcgen [fourSymbols]
  all_goals s_go
  all_goals (have q := four_of (a := a) (b := b) (c := c) (d := d) a! a! a! a!)
  · exact q.1
  · exact q.2.1
  · exact q.2.2
go_spec fourSymbols.correct
theorem bitWriter.encSymbol.correct : bitWriter.encSymbol.spec := by
  intro b ct s
  vcgen [bitWriter.encSymbol]
  all_goals s_ptr b
  all_goals (have e := conv8_i s; have l := s.toNat_lt)
  · omega
  · omega
  · rw [e]; exact (sym_of a! a! a!).1
  · rw [e]; exact (sym_of a! a! a!).2
go_spec bitWriter.encSymbol.correct
theorem bitWriter.addBits16Clean.correct : bitWriter.addBits16Clean.spec := by
  intro b v n
  vcgen [bitWriter.addBits16Clean]
  all_goals s_ptr b
  all_goals (have room : (b.nBits.toNat : Int) + n.toNat ≤ 64 := by omega)
  · exact (fencgo.add_of (b := fse b) b! room (fencgo.one_val b! b!)).1
  · exact (fencgo.add_of (b := fse b) b! room (fencgo.one_val b! b!)).2
go_spec bitWriter.addBits16Clean.correct
theorem bitWriter.flushAlign.correct : bitWriter.flushAlign.spec := by
  intro b
  vcgen [bitWriter.flushAlign]
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | exact fencgo.aligning_zero (b := fse b)
    | exact Int.natCast_nonneg _
    | exact fencgo.aligning_all (b := fse b) b! b! b! b!
    | exact fencgo.aligning_room (b := fse b) b! b! b! a!
    | exact aligning_next a! a! a! a! a! a!
    | (have q := fencgo.next_nat b!; have l := UInt8.lt_iff_toNat_lt.1 (b! : _ < (b.nBits + 7) >>> 3); omega)
go_spec bitWriter.flushAlign.correct
theorem bitWriter.close.correct : bitWriter.close.spec := by
  intro b
  vcgen [bitWriter.close]
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | exact fencgo.closed_of (b := fse b) (c := fse _) b! b!
    | (have h : (Option.getD _ default : bitWriter).out.data.size = b.out.data.size := fencgo.added_out (b := fse b) (c := fse _) b!; omega)
go_spec bitWriter.close.correct
set_option maxRecDepth 4000
set_option hygiene false in
/-- What the conditions of `compress1xDo` say of the numbers. -/
local macro "s_facts" : tactic => `(tactic| (
  have z0 : Int64.toInt 0 = 0 := rfl; have z1 : Int64.toInt 1 = 1 := rfl; have z2 : Int64.toInt 2 = 2 := rfl; have z3 : Int64.toInt 3 = 3 := rfl; have z8 : UInt8.toNat 0 = 0 := rfl
  have C := coded_size a!; have T := tail a!
  try have I := tail_at a! a! a!
  try have P := (a! : writing _ _ _ _ _ _).1
  try have N := near a! (by omega) (by omega) a!
  try have M := more a! a! a! a!
  try have Q := no_room P a! a! a!
  try have S := stops a! a! a! a! a! a! a!
  try obtain ⟨m, m1, m2, m3⟩ := S
  try have F := (a! : flushed _ _ _ _).1
  try have J := joined_nums a!
  try have D := eq_size a!
  try have K := keeps_len a!
  try simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt] at *
  try have A := ending_bits a! a! a! a! a! (by omega)
  try simp only [conv8_64, conv8_i, fencgo.conv64_8, Int.toNat_natCast, len_int]))
theorem Scratch.compress1xDo.correct : Scratch.compress1xDo.spec := by
  intro s dst src
  vcgen [Scratch.compress1xDo]
  all_goals z_dead
  all_goals go_zeta
  all_goals (rcases s with _ | s)
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first | exact absurd True.intro a! | with_reducible assumption | skip
  all_goals try simp only [mod4, tmod_size] at *
  z_all
    s_facts
    first
    | with_reducible assumption
    | with_reducible exact rfl
    | with_reducible exact begins_size a!
    | with_reducible exact eq_self
    | with_reducible exact unwritten_self
    | with_reducible exact byte_less a!
    | with_reducible exact clean_new
    | with_reducible exact writing_waits a!
    | with_reducible exact writing_keep a! a! (by omega)
    | with_reducible exact writing_start a! a! a! a! a! a! a!
    | with_reducible exact writing_next a! a! a! a! a! a! a! a! (by omega) a! (by omega) a! a! a! a! a! a! a!
    | with_reducible exact writing_clean a! a!
    | with_reducible exact ending_zero a!
    | with_reducible exact ending_next a! a! a! a! a! a! a! (by omega) a! a!
    | with_reducible exact (entry_of a! a! a! a! (by omega)).1
    | with_reducible exact added_eq a! a!
    | with_reducible exact (written a! a! a! a! a! a! a! a! a! a! a!).1
    | with_reducible exact (written a! a! a! a! a! a! a! a! a! a! a!).2
    | with_reducible exact grown a! Q a! (by omega) (by omega)
    | with_reducible exact stopped a! (by omega) (by omega) (by omega) (by omega)
    | omega
    | skip
go_spec Scratch.compress1xDo.correct
end streamgo
