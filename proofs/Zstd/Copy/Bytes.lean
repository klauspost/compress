import Zstd.Call
import Zstd.Copy.View
/-! The bytes that contracts name, as what the proofs about copies say of the output. -/
namespace Zstd.Copy
open Zstd.Asm
open VG (Mem Addr)

theorem bytes_len (a : Addr) (n : Nat) : (bytes mem a n).length = n := by simp [bytes]
theorem bytes_get {a : Addr} {n j : Nat} (h : j < n) (hi : a.toNat + n < 281474976710656) : (bytes mem a n).getD j 0 = flat mem (a.toNat + j) := by
  rw [bytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  simp only [Option.map_some, Option.getD_some, flat]; congr 1; bv_omega
/-- What was decoded before. -/
theorem is_view {mem : Mem} {a b : Addr} {n k : Nat} (h3 : a.toNat + n < 281474976710656) (h2 : b.toNat + k < 281474976710656) :
    Is (view (flat mem) a.toNat n (flat mem) b.toNat) (bytes mem a n ++ bytes mem b k) := by
  intro i hi
  rw [List.length_append, bytes_len, bytes_len] at hi
  simp only [view]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [bytes_len]; assumption), ← List.getD_eq_getElem?_getD]; exact bytes_get (by assumption) h3
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bytes_len]; omega), ← List.getD_eq_getElem?_getD, bytes_len]; exact bytes_get (by omega) (by omega)
theorem is_eq {mem mem' : Mem} {V : Nat → Asm.Byte} {a b : Addr} {n k : Nat} {o : List Asm.Byte} (h : Is V o) (l : o.length = n + k) (h1 : ∀ j, j < n → V j = mem (a + BitVec.ofNat 64 j))
    (h2 : ∀ j, j < k → V (n + j) = mem' (b + BitVec.ofNat 64 j)) : o = bytes mem a n ++ bytes mem' b k := by
  refine List.ext_getElem (by rw [List.length_append, bytes_len, bytes_len, l]) fun i i1 i2 => ?_
  have := h i i1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i1, Option.getD_some] at this
  rw [this, List.getElem_append]
  split
  · rename_i c; rw [bytes_len] at c; rw [h1 i c]; simp [bytes]
  · rename_i c; rw [bytes_len] at c; simp only [bytes, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← h2 (i - n) (by omega)]; congr 1; omega

end Zstd.Copy
