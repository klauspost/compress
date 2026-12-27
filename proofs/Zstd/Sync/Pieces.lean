import Zstd.Sync.Contract
import Zstd.Copy.Seq
import Zstd.Dec.Reads
import Zstd.Sync.Code
/-! The blocks of `decodeSync`, as the pieces that the proofs are about: the reads that it shares with `decode`, the copies that it shares with
`executeSimple`, and the rest. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Sync
open Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Huff (V)
open Zstd.Dec (Fills Names Reads)

/-! ### The reads -/
/-- Where the three numbers of a sequence are kept. -/
def nv : V → Part → R | .arm64, .ll => .f0 | .arm64, .ml => .f2 | .arm64, .off => .f1 | _, .ll => .f7 | _, .ml => .f6 | _, .off => .f5
def sto (v : V) (p : Part) : List (Ln Lab) := [.i (.mov (nv v p) (.r (Dec.rg v)))]
def names : Names Lab := ⟨.main_loop, .fill_end, .fill_byte_by_byte, .fill_check_overread, .fill_2_end, .fill_2_byte_by_byte, .fill_2_check_overread, .error_overread, .skip_update⟩
theorem reads (v : V) (k : Kind) : Reads (code v k) .sync v (fls k) (sto v) names := by
  cases v <;> cases k <;> exact ⟨rfl, rfl, rfl, by first | exact ⟨rfl, rfl, rfl, rfl⟩ | rfl⟩

/-! ### The copies -/
def labs : Labs Lab := ⟨.copy_1_end, .check_offset, .error_match_off_too_big, .copy_4_loop, .copy_4_end, .copy_all_from_history, .copy_5_end, .copy_match, .copy_overlapping_match,
  .copy_2_long, .copy_slow_3, .copy_3_blocks, .handle_loop,
  .copy_1_loop, .copy_1_small, .copy_1_move_3, .copy_1_move_1or2, .copy_1_move_4through7, .copy_1_move_8through16,
  .copy_4_loop, .copy_4_small, .copy_4_move_3, .copy_4_move_4through7, .copy_4_move_8through16,
  .copy_5_loop, .copy_5_small, .copy_5_move_3, .copy_5_move_1or2, .copy_5_move_4through7, .copy_5_move_8through16,
  .copy_2_loop, .copy_2_small, .copy_2_move_3, .copy_2_move_1or2, .copy_2_move_4through7, .copy_2_move_8through16, .copy_2_end, .copy_1, .copy_2, .copy_3⟩
theorem blocks (v : V) (k : Kind) : Blocks (code v k) .sync v (slk k) labs := by
  cases v <;> cases k <;>
  exact ⟨⟨rfl, rfl, rfl, fun h => (by cases h), rfl, rfl⟩, ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, by
    first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl⟩⟩
/-- Where the end of the output is. -/
def eo : V → R | .arm64 => .f5 | _ => .f8
/-- Is there room for the sequence, and for what the copies may write behind it? -/
def spc (v : V) (z : Slack) : List (Ln Lab) := (match v with
  | .arm64 => .i (.add .r14 (nl .sync v) (.r (nm .sync v))) :: (match z with | .over => [.i (.add .r14 .r14 (.i 32))] | .exact => [])
  | _ => [.i (.lea .r14 ⟨.k0, nl .sync v, some (nm .sync v), z.n, 0, .x1⟩)]) ++
  [.i (.add .r14 .r14 (.r (rq .sync v))), .i (.cmp .r14 (.r (eo v))), .jcc .a .error_not_enough_space]
theorem mlo_eq (v : V) (k : Kind) : code v k .match_len_ofs_ok = spc v (slk k) ++ lits .sync v labs (slk k) := by cases v <;> cases k <;> rfl

/-! ### The rest, which is the same for all variants of a processor -/
def ctl : List Lab := [.entry, .skip_update, .after_adjust, .error_match_len_ofs_mismatch, .handle_loop, .loop_finished, .error_overread, .error_match_off_too_big,
  .error_not_enough_space, .error_not_enough_literals, .adjust_offsetB_1_or_0, .adjust_offset_nonzero, .adjust_skip, .adjust_offset_maybezero]
theorem ctl_eq (v : V) (k : Kind) : ∀ l, l ∈ ctl → code v k l = code v .two l := by
  simp only [ctl, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  cases v <;> cases k <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Zstd.Sync
