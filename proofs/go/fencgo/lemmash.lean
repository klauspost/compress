import fencgo.lemmast
import Bridge.ShareNums
/-! What `normalizeCount` is given and leaves, for the steps of `Bridge/ShareNums.lean`. -/
open Go2Lean Bridge Bridge.Sharing Zstd.Written
namespace fencgo
/-- How many values are counted. -/
abbrev vals (d : Scratch) : Nat := d.br.b.data.size - d.br.off.toInt.toNat
variable {d e : Scratch}
theorem uncounted.fields (u : uncounted d e) : e.symbolLen = d.symbolLen ∧ e.actualTableLog = d.actualTableLog ∧ e.count = d.count ∧ e.br = d.br ∧ e.norm.data.size = d.norm.data.size := by
  obtain ⟨ns, rfl, h⟩ := u; exact ⟨rfl, rfl, rfl, rfl, h⟩
theorem tally.to (h : tally d) (u : uncounted d e) : tally e := by
  obtain ⟨ns, rfl, z⟩ := u; obtain ⟨a, b, c⟩ := h; exact ⟨a, z.trans b, c⟩
theorem tally.norm {ns : Slice Int16} (h : tally d) (z : ns.data.size = d.norm.data.size) : tally { d with norm := ns } := h.to ⟨ns, rfl, z⟩
/-- fse calls `remain` twice: both results are this number. -/
theorem of_vals (h : 0 ≤ d.br.off.toInt ∧ d.br.off.toInt ≤ d.br.b.data.size) : (Int64.ofInt ((d.br.b.data.size - d.br.off.toInt.toNat : Nat) : Int)).toInt = ((d.br.b.data.size - d.br.off.toInt.toNat : Nat) : Int) := by
  have := d.br.b.size_lt; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
theorem vals_is (h : 0 ≤ d.br.off.toInt ∧ d.br.off.toInt ≤ d.br.b.data.size) (a : Int64) :
    a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt ↔ a = Int64.ofInt ((d.br.b.data.size - d.br.off.toInt.toNat : Nat) : Int) := by
  rw [← Int64.toInt_inj, of_vals h]; omega
theorem len_sub {b : Slice UInt8} {o : Int64} (h0 : 0 ≤ o.toInt) (h : o.toInt ≤ (b.data.size : Int)) : (b.len - o).toInt = (b.data.size : Int) - o.toInt := by
  have := b.size_lt
  rw [Int64.toInt_sub, Slice.toInt_len, Slice.size_eq, Int.bmod_eq_of_le] <;> omega
end fencgo
