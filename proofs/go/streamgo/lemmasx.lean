import streamgo.lemmas
import Bridge.StreamLoops
import Bridge.Part
/-! The numbers and the bits in the loops of huff0's `compress1xDo`. -/
open Go2Lean Bridge Zstd.Written
namespace streamgo
open fencgo (nats)
variable {src dst buf b : Slice UInt8} {n i p : Int64} {s : Scratch}
theorem and3 {x : Int64} (h : 0 ≤ x.toInt) : (x &&& 3).toInt = x.toInt % 4 := by
  have e : (x &&& 3).toBitVec.toNat = x.toBitVec.toNat % 4 := by
    rw [Int64.toBitVec_and, BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have a (y : Int64) (q : y.toBitVec.toNat < 2 ^ 63) : y.toInt = y.toBitVec.toNat := by
    show y.toBitVec.toInt = _; rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  have l : x.toBitVec.toNat < 2 ^ 63 := by
    have h : 0 ≤ x.toBitVec.toInt := h
    rw [BitVec.toInt_eq_toNat_cond] at h; have := x.toBitVec.isLt; split at h <;> omega
  rw [a _ (by omega), a _ l, e]; omega
/-- The bytes that `compress1xDo` writes first are those behind the last full four. -/
theorem tail (h : (src.data.size : Int) < 1073741824) : (src.len &&& 3).toInt = (src.data.size : Int) % 4 ∧ (src.len - (src.len &&& 3)).toInt = src.data.size - (src.data.size : Int) % 4 ∧
    (src.len - (src.len &&& 3) - 4).toInt = src.data.size - (src.data.size : Int) % 4 - 4 := by
  have l := len_int src
  have a : (src.len &&& 3).toInt = (src.data.size : Int) % 4 := by rw [and3 (by omega), l]
  have b : (src.len - (src.len &&& 3)).toInt = src.data.size - (src.data.size : Int) % 4 := by rw [sub_ok (by omega), l, a]
  have f : Int64.toInt 4 = 4 := rfl
  exact ⟨a, b, by rw [sub_ok (by omega), b, f]⟩
theorem tail_at (h : (src.data.size : Int) < 1073741824) (h0 : 0 ≤ i.toInt) (h3 : i.toInt ≤ 3) :
    (src.len - (src.len &&& 3) + i - 1).toInt = src.data.size - (src.data.size : Int) % 4 + i.toInt - 1 ∧ (i - 1).toInt = i.toInt - 1 := by
  obtain ⟨-, a, -⟩ := tail h
  have o : Int64.toInt 1 = 1 := rfl
  have c : (src.len - (src.len &&& 3) + i).toInt = src.data.size - (src.data.size : Int) % 4 + i.toInt := by rw [add_ok (by omega), a]
  exact ⟨by rw [sub_ok (by omega), c, o], by rw [sub_ok (by omega), o]⟩
theorem near {w : bitState} (_ : writing s dst buf w src n) (h0 : -4 ≤ n.toInt) (h : n.toInt + 4 ≤ (src.data.size : Int)) (h1 : (src.data.size : Int) < 1073741824) : (n + 4).toInt = n.toInt + 4 ∧ (n - 4).toInt = n.toInt - 4 := by
  have f : Int64.toInt 4 = 4 := rfl
  exact ⟨by rw [add_ok (by omega), f], by rw [sub_ok (by omega), f]⟩
theorem div_int {a : Int64} {k : Int64} (hk : 0 < k.toInt) (h0 : -4611686018427387904 ≤ a.toInt) (h1 : a.toInt < 4611686018427387904) : (a / k).toInt = a.toInt.tdiv k.toInt := by
  have := Int.natAbs_tdiv_le_natAbs a.toInt k.toInt
  rw [Int64.toInt_div, Int.bmod_eq_of_le] <;> omega
theorem more {w : bitState} (_ : writing s dst buf w src n) (h0 : 0 ≤ n) (h : n.toInt + 4 ≤ (src.data.size : Int)) (h1 : (src.data.size : Int) < 1073741824) : ((n / 4 + 1) * 6 + 8).toInt = (n.toInt / 4 + 1) * 6 + 8 := by
  have h0 : 0 ≤ n.toInt := Int64.le_iff_toInt_le.1 h0
  have f : Int64.toInt 4 = 4 := rfl
  have f1 : Int64.toInt 1 = 1 := rfl
  have f6 : Int64.toInt 6 = 6 := rfl
  have f8 : Int64.toInt 8 = 8 := rfl
  have a : (n / 4).toInt = n.toInt / 4 := by rw [div_int (by omega) (by omega) (by omega), f, Int.tdiv_eq_ediv_of_nonneg h0]
  have b : (n / 4 + 1).toInt = n.toInt / 4 + 1 := by rw [add_ok (by omega), a, f1]
  have c : ((n / 4 + 1) * 6).toInt = (n.toInt / 4 + 1) * 6 := by rw [Int64.toInt_mul, b, f6, Int.bmod_eq_of_le] <;> omega
  rw [add_ok (by omega), c, f8]
/-- How many times four symbols have room. -/
theorem room (h0 : 0 ≤ p.toInt) (h : p.toInt ≤ (buf.data.size : Int)) (h1 : (buf.data.size : Int) < 1125899906842624) : ((buf.len - p - 8) / 6).toInt = ((buf.data.size : Int) - p.toInt - 8).tdiv 6 := by
  have l := len_int buf
  have f6 : Int64.toInt 6 = 6 := rfl
  have f8 : Int64.toInt 8 = 8 := rfl
  have a : (buf.len - p).toInt = buf.data.size - p.toInt := by rw [sub_ok (by omega), l]
  have b : (buf.len - p - 8).toInt = buf.data.size - p.toInt - 8 := by rw [sub_ok (by omega), a, f8]
  rw [div_int (by omega) (by omega) (by omega), b, f6]
theorem no_room (h0 : 0 ≤ p.toInt) (h : p.toInt ≤ (buf.data.size : Int)) (h1 : (buf.data.size : Int) < 1125899906842624) (k : (buf.len - p - 8) / 6 ≤ 0) : (buf.data.size : Int) - p.toInt < 14 := by
  have k := Int64.le_iff_toInt_le.1 k
  rw [room h0 h h1, show Int64.toInt 0 = 0 from rfl] at k
  by_cases q : (buf.data.size : Int) - p.toInt < 14
  · exact q
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at k; omega
theorem stops {w : bitState} (k : ¬ (buf.len - w.pos - 8) / 6 ≤ 0) (hw : writing s dst buf w src n) (h : w.pos.toInt ≤ (buf.data.size : Int)) (h1 : (buf.data.size : Int) < 1125899906842624) (hn : -4 ≤ n.toInt)
    (hs : n.toInt + 4 ≤ (src.data.size : Int)) (h2 : (src.data.size : Int) < 1073741824) :
    ∃ m : Int, 1 ≤ m ∧ 6 * m + 8 ≤ (buf.data.size : Int) - w.pos.toInt ∧ (max (n - 4 * ((buf.len - w.pos - 8) / 6)) (-4)).toInt = max (n.toInt - 4 * m) (-4) := by
  have h0 := hw.1
  have r := room h0 h h1
  have z : Int64.toInt 0 = 0 := rfl
  have f : Int64.toInt 4 = 4 := rfl
  have g : Int64.toInt (-4) = -4 := rfl
  have k : 0 < ((buf.len - w.pos - 8) / 6).toInt := by
    have := mt Int64.le_iff_toInt_le.2 k; omega
  have d : 0 ≤ (buf.data.size : Int) - w.pos.toInt - 8 := by
    by_cases q : (buf.data.size : Int) - w.pos.toInt - 8 < 0
    · have := Int.tdiv_nonneg (a := -((buf.data.size : Int) - w.pos.toInt - 8)) (b := 6) (by omega) (by omega)
      rw [Int.neg_tdiv] at this; omega
    · omega
  rw [Int.tdiv_eq_ediv_of_nonneg d] at r
  have m : (4 * ((buf.len - w.pos - 8) / 6)).toInt = 4 * ((buf.len - w.pos - 8) / 6).toInt := by rw [Int64.toInt_mul, f, Int.bmod_eq_of_le] <;> omega
  refine ⟨((buf.len - w.pos - 8) / 6).toInt, by omega, by omega, ?_⟩
  rw [max_int, sub_ok (by omega), m, g]
/-- What the outer loop counts down: with a new buffer, only the second part gets less. -/
theorem spare {d : Int} (h : 1 ≤ d) : 0 ≤ Int.tdiv 14 d ∧ Int.tdiv 14 d ≤ 14 ∧ (d ≤ 14 → 1 ≤ Int.tdiv 14 d) ∧ (15 ≤ d → Int.tdiv 14 d = 0) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by decide)]
  refine ⟨Int.ediv_nonneg (by decide) (by omega), Int.ediv_le_self _ (by decide), fun q => (Int.le_ediv_iff_mul_le (by omega)).2 (by omega), fun q => Int.ediv_eq_zero_of_lt (by decide) (by omega)⟩
theorem mod4 {x : Int} : x.tmod 4 = 0 ↔ x % 4 = 0 := ⟨fun h => Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero h), fun h => Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero h)⟩
theorem tmod_size {a : Nat} : (a : Int).tmod 4 = (a : Int) % 4 := Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)
theorem grown {B B' p n : Int} {k : Nat} (h : (4 * (n + 4) + Int.tdiv 14 (B - p + 1)).toNat = k) (h1 : B - p < 14) (h2 : p ≤ B) (h3 : p + 14 ≤ B') (hn : -4 ≤ n) : (4 * (n + 4) + Int.tdiv 14 (B' - p + 1)).toNat < k := by
  have a := spare (d := B - p + 1) (by omega); have b := spare (d := B' - p + 1) (by omega); omega
theorem stopped {B B' p p' n n' : Int} {k : Nat} (h : (4 * (n + 4) + Int.tdiv 14 (B - p + 1)).toNat = k) (h1 : p ≤ B) (h2 : p' ≤ B') (h3 : n' ≤ n - 4) (hn : -4 ≤ n') : (4 * (n' + 4) + Int.tdiv 14 (B' - p' + 1)).toNat < k := by
  have a := spare (d := B - p + 1) (by omega); have b := spare (d := B' - p' + 1) (by omega); omega
/-! The bits. -/
theorem aligning_next {b : bitWriter} {a a' : Slice UInt8} {i : UInt8} {c : UInt64} (cl : clean b) (hi : i < (b.nBits + 7) >>> 3) (g : aligning b a i) (hc : (c.toNat : Int) = b.bitContainer.toNat)
    (h : a'.data.size = a.data.size + 1) (e : ∀ k : Nat, a'.data[k]! = if k = a.data.size then conv (if (i * 8).toNat < 64 then c >>> UInt64.ofNat (i * 8).toNat else 0) else a.data[k]!) : aligning b a' (i + 1) :=
  fencgo.aligning_next (b := fse b) cl hi g hc h e
abbrev lens (s : Scratch) : List Nat := s.cTable.data.toList.map (·.nBits.toNat)
abbrev vals (s : Scratch) : List Nat := s.cTable.data.toList.map (·.val.toNat)
theorem coded_size (c : coded s) : (s.cTable.data.size : Int) ≤ 256 := by
  have := (show Code (lens s) (vals s) _ from c).complete.2.1; simp at this; omega
/-- The entry with which a byte of the input is written. -/
theorem entry_of {t : Slice cTableEntry} (g : begins s.cTable t) (c : coded s) (k : known s src) (l : (s.actualTableLog.toNat : Int) ≤ 11) {j : Nat} (hj : j < src.data.size) :
    small t.data[(src.data[j]!).toNat]! ∧ (t.data[(src.data[j]!).toNat]!).nBits.toNat = (lens s).getD (src.data[j]!).toNat 0 ∧ (t.data[(src.data[j]!).toNat]!).val.toNat = (vals s).getD (src.data[j]!).toNat 0 ∧
    (src.data[j]!).toNat < (lens s).length ∧ (lens s).getD (src.data[j]!).toNat 0 ≠ 0 := by
  have c : Code (lens s) (vals s) s.actualTableLog.toNat := c
  have m : (src.data[j]!).toNat ∈ nats src := List.mem_map.2 ⟨_, by rw [getElem!_pos src.data j hj]; exact Array.mem_toList_iff.2 (Array.getElem_mem hj), rfl⟩
  obtain ⟨k1, k2⟩ := (show Known (lens s) (nats src) from k) _ m
  have k3 : (src.data[j]!).toNat < s.cTable.data.size := by simpa using k1
  have e : t.data[(src.data[j]!).toNat]! = s.cTable.data[(src.data[j]!).toNat]! := g.2 _ k3
  have n : (t.data[(src.data[j]!).toNat]!).nBits.toNat = (lens s).getD (src.data[j]!).toNat 0 := by rw [e]; simp [List.getD_eq_getElem?_getD, k3]
  have v : (t.data[(src.data[j]!).toNat]!).val.toNat = (vals s).getD (src.data[j]!).toNat 0 := by rw [e]; simp [List.getD_eq_getElem?_getD, k3]
  have a : (lens s).getD (src.data[j]!).toNat 0 ≤ s.actualTableLog.toNat := c.complete.2.2.1 _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k1]; exact List.getElem_mem k1)
  exact ⟨⟨by omega, by rw [n, v]; exact (c.code _ k1 k2).1⟩, n, v, k1, k2⟩
theorem bits_lt (c : coded s) (l : (s.actualTableLog.toNat : Int) ≤ 11) (x : Nat) : (lens s).getD x 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : x < (lens s).length
  · rw [List.getElem?_eq_getElem h]
    have := (show Code (lens s) (vals s) _ from c).complete.2.2.1 _ (List.getElem_mem h)
    show (lens s)[x] < 256; omega
  · rw [List.getElem?_eq_none (by omega)]; decide
theorem drop_at {j : Nat} (h : j < src.data.size) : (nats src).drop j = (src.data[j]!).toNat :: (nats src).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_map, Array.getElem_toList, getElem!_pos src.data j h]
theorem byte_less {c t : Slice cTableEntry} (g : begins c t) {x : UInt8} : (x.toNat : Int) < (t.data.size : Int) := by have := x.toNat_lt; have := g.1; omega
theorem clean_new : clean { out := dst } := ⟨Nat.zero_le 64, Nat.one_pos⟩
theorem eq_self : eq dst dst := rfl
theorem unwritten_self : unwritten s s := rfl
theorem eq_size {a b : Slice UInt8} (h : eq a b) : (a.data.size : Int) = b.data.size := by have h : a = b := h; rw [h]
theorem keeps_len {b : bitWriter} {r : Slice UInt8} (_ : keeps b.out r b.out.len) : Int64.toInt b.out.len = b.out.data.size := len_int _
theorem joined_nums {w q : bitState} {v n : UInt64} (h : joined w q v n) : q.pos.toInt = w.pos.toInt ∧ q.nb.toNat = w.nb.toNat + n.toNat := ⟨by rw [h.1], h.2.1⟩
theorem nats_inj {a b : Slice UInt8} (h : nats a = nats b) : a = b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  congr 1
  exact Array.toList_inj.1 ((List.map_inj_right fun _ _ q => UInt8.toNat_inj.1 q).1 h)
theorem added_eq {b r : bitWriter} {v : UInt16} {n : UInt8} (h : added b r v n) (q : eq b.out dst) : eq r.out dst := (nats_inj h.1).trans q
theorem begins_size {c t : Slice cTableEntry} (g : begins c t) : (t.data.size : Int) = 256 := by have := g.1; omega
theorem ending_bits {b r : bitWriter} {t : Slice cTableEntry} {j : Nat} (g : begins s.cTable t) (c : coded s) (k : known s src) (l : (s.actualTableLog.toNat : Int) ≤ 11)
    (a : added b r (t.data[((src.data[j]!).toNat : Int).toNat]!).val (t.data[((src.data[j]!).toNat : Int).toNat]!).nBits) (hj : j < src.data.size) : (r.nBits.toNat : Int) ≤ b.nBits.toNat + 11 := by
  have q : r.nBits.toNat = b.nBits.toNat + _ := a.2.1
  have := (entry_of g c k l hj).1.1
  rw [Int.toNat_natCast] at q; omega
theorem ending_zero (h : (src.data.size : Int) < 1073741824) : ending s dst { out := dst } src (src.len - (src.len &&& 3)) (src.len &&& 3) := by
  obtain ⟨a, b, -⟩ := tail h
  show Writing (nats dst) (nats dst) 0 0 dst.data.size ((nats src).drop _) _ _
  rw [a, b, List.drop_of_length_le (by rw [nats_len]; omega), ← nats_len dst]; exact Writing.start
theorem ending_next {b r : bitWriter} {t : Slice cTableEntry} (g : begins s.cTable t) (c : coded s) (k : known s src) (l : (s.actualTableLog.toNat : Int) ≤ 11) (h : (src.data.size : Int) < 1073741824) (h0 : Int64.toInt 0 < i.toInt) (h3 : i.toInt ≤ 3)
    (hi : i.toInt ≤ (src.data.size : Int) % 4) (e : ending s dst b src (src.len - (src.len &&& 3)) i)
    (a : added b r (t.data[((src.data[(src.len - (src.len &&& 3) + i - 1).toInt.toNat]!).toNat : Int).toNat]!).val (t.data[((src.data[(src.len - (src.len &&& 3) + i - 1).toInt.toNat]!).toNat : Int).toNat]!).nBits) :
    ending s dst r src (src.len - (src.len &&& 3)) (i - 1) := by
  have h0 : 0 < i.toInt := h0
  obtain ⟨-, n1, -⟩ := tail h
  obtain ⟨n2, n3⟩ := tail_at h (by omega) h3
  rw [Int.toNat_natCast] at a
  obtain ⟨j, hj, e2⟩ : ∃ j : Nat, j < src.data.size ∧ (src.len - (src.len &&& 3) + i - 1).toInt.toNat = j := ⟨_, by omega, rfl⟩
  rw [e2] at a
  obtain ⟨-, en, ev, eu⟩ := entry_of g c k l hj
  obtain ⟨-, a2, a3⟩ := a
  have a2 : r.nBits.toNat = b.nBits.toNat + _ := a2
  have a3 : r.bitContainer.toNat = put b.bitContainer.toNat b.nBits.toNat _ _ := a3
  have e : Writing (nats dst) (nats dst) b.bitContainer.toNat b.nBits.toNat dst.data.size ((nats src).drop _) (lens s) _ := e
  show Writing (nats dst) (nats dst) r.bitContainer.toNat r.nBits.toNat dst.data.size ((nats src).drop _) (lens s) _
  rw [a2, a3, en, ev, show ((src.len - (src.len &&& 3)).toInt + (i - 1).toInt).toNat = j by omega, drop_at hj]
  rw [show ((src.len - (src.len &&& 3)).toInt + i.toInt).toNat = j + 1 by omega] at e
  exact e.sym c eu (bits_lt c l _)
theorem writing_start {b : bitWriter} (h : (src.data.size : Int) < 1073741824) (h0 : 0 ≤ i.toInt) (h1 : ¬ Int64.toInt 0 < i.toInt) (e : ending s dst b src (src.len - (src.len &&& 3)) i) (q : eq b.out dst) (k : keeps b.out buf b.out.len)
    (r : Int64.toInt b.out.len + Int64.toInt 0 ≤ (buf.data.size : Int)) : writing s dst buf { c := b.bitContainer, nb := conv b.nBits, pos := b.out.len } src (src.len - (src.len &&& 3) - 4) := by
  have z : Int64.toInt 0 = 0 := rfl
  obtain ⟨-, n1, n2⟩ := tail h
  have q : b.out = dst := q
  rw [q] at k r ⊢
  have l := len_int dst
  refine ⟨by show 0 ≤ dst.len.toInt; omega, ?_⟩
  show Writing (nats dst) (nats buf) b.bitContainer.toNat (conv b.nBits : UInt64).toNat dst.len.toInt.toNat ((nats src).drop _) (lens s) _
  have k : (nats buf).take dst.len.toInt.toNat = (nats dst).take dst.len.toInt.toNat := k
  have e : Writing (nats dst) (nats dst) b.bitContainer.toNat b.nBits.toNat dst.data.size ((nats src).drop _) (lens s) _ := e
  rw [conv8_64, show dst.len.toInt.toNat = dst.data.size by omega, show ((src.len - (src.len &&& 3) - 4).toInt + 4).toNat = ((src.len - (src.len &&& 3)).toInt + i.toInt).toNat by omega]
  rw [show dst.len.toInt.toNat = dst.data.size by omega] at k
  exact e.keep (by rw [nats_len]; omega) k
theorem writing_keep {w : bitState} (h : writing s dst buf w src n) (k : keeps buf b w.pos) (r : w.pos.toInt ≤ (b.data.size : Int)) : writing s dst b w src n :=
  ⟨h.1, Writing.keep h.2 (by have := h.1; rw [List.length_map, Array.length_toList]; omega) k⟩
theorem writing_waits {w : bitState} (h : writing s dst buf w src n) : waits w := h.2.2.2.2.1.1
theorem writing_next {w w' q : bitState} {t : Slice cTableEntry} {v m : UInt64} {i0 i1 i2 i3 : Int64} (g : begins s.cTable t) (c : coded s) (k : known s src) (l : (s.actualTableLog.toNat : Int) ≤ 11) (hs : (src.data.size : Int) < 1073741824)
    (h : writing s dst buf w src n) (f : flushed buf b w w') (hb : (b.data.size : Int) = buf.data.size) (hp : w.pos.toInt + 8 ≤ (buf.data.size : Int)) (hn : (w.nb.toNat : Int) ≤ 51) (n0 : 0 ≤ n.toInt) (n4 : n.toInt + 4 ≤ (src.data.size : Int))
    (e3 : i3.toInt = n.toInt + Int64.toInt 3) (e2 : i2.toInt = n.toInt + Int64.toInt 2) (e1 : i1.toInt = n.toInt + Int64.toInt 1) (e0 : i0.toInt = n.toInt + Int64.toInt 0)
    (o : four t.data[(conv src.data[i3.toInt.toNat]! : Int64).toInt.toNat]! t.data[(conv src.data[i2.toInt.toNat]! : Int64).toInt.toNat]! t.data[(conv src.data[i1.toInt.toNat]! : Int64).toInt.toNat]!
      t.data[(conv src.data[i0.toInt.toNat]! : Int64).toInt.toNat]! v m) (j : joined w' q v m) : writing s dst b q src (n - 4) := by
  have z0 : Int64.toInt 0 = 0 := rfl
  have z1 : Int64.toInt 1 = 1 := rfl
  have z2 : Int64.toInt 2 = 2 := rfl
  have z3 : Int64.toInt 3 = 3 := rfl
  obtain ⟨p, hp0⟩ : ∃ p : Nat, n.toInt = p := ⟨n.toInt.toNat, by omega⟩
  simp only [conv8_i, Int.toNat_natCast] at o
  rw [show i3.toInt.toNat = p + 3 by omega, show i2.toInt.toNat = p + 2 by omega, show i1.toInt.toNat = p + 1 by omega, show i0.toInt.toNat = p by omega] at o
  obtain ⟨-, a1, b1, u1⟩ := entry_of g c k l (show p + 3 < src.data.size by omega)
  obtain ⟨-, a2, b2, u2⟩ := entry_of g c k l (show p + 2 < src.data.size by omega)
  obtain ⟨-, a3, b3, u3⟩ := entry_of g c k l (show p + 1 < src.data.size by omega)
  obtain ⟨-, a4, b4, u4⟩ := entry_of g c k l (show p < src.data.size by omega)
  obtain ⟨o1, o2⟩ := o
  rw [a1, a2, a3, a4] at o1
  rw [a1, a2, a3, a4, b1, b2, b3, b4] at o2
  obtain ⟨j1, j2, j3⟩ := j
  obtain ⟨f1, f2, f3, f4⟩ := f
  obtain ⟨w0, W⟩ := h
  have W : Writing (nats dst) (nats buf) w.c.toNat w.nb.toNat w.pos.toInt.toNat ((nats src).drop _) (lens s) s.actualTableLog.toNat := W
  have ep : w'.pos.toInt.toNat = w.pos.toInt.toNat + w.nb.toNat / 8 := by omega
  have F := W.flush (out' := nats b) (by rw [nats_len, nats_len]; omega) (by rw [nats_len]; omega) (by rw [← ep]; exact f4)
  have R := F.four c (bits_lt c l) u1 u2 u3 u4
  rw [← o2, ← o1, ← f3, ← f2, ← j3, ← j2, ← ep, ← j1, show (n.toInt + 4).toNat = p + 3 + 1 by omega, ← drop_at (show p + 3 < src.data.size by omega), ← drop_at (show p + 2 < src.data.size by omega),
    ← drop_at (show p + 1 < src.data.size by omega), ← drop_at (show p < src.data.size by omega)] at R
  refine ⟨by rw [j1]; omega, ?_⟩
  have n5 := (near (dst := dst) (buf := buf) (w := w) (s := s) ⟨w0, W⟩ (by omega) n4 hs).2
  show Writing (nats dst) (nats b) q.c.toNat q.nb.toNat q.pos.toInt.toNat ((nats src).drop ((n - 4).toInt + 4).toNat) (lens s) s.actualTableLog.toNat
  rw [n5, show (n.toInt - 4 + 4).toNat = p by omega]; exact R
/-- What the end of `compress1xDo` leaves. -/
theorem written {w : bitState} {a o : Slice UInt8} (h : writing s dst buf w src n) (hs : (src.data.size : Int) < 1073741824) (n0 : ¬ Int64.toInt 0 ≤ n.toInt) (n1 : -4 ≤ n.toInt) (n2 : n.toInt % 4 = 0) (hn : (w.nb.toNat : Int) ≤ 51)
    (hp : w.pos.toInt ≤ (buf.data.size : Int)) (hr : w.pos.toInt ≤ (dst.data.size : Int) + 2 * ((src.data.size : Int) - n.toInt)) (ha : (a.data.size : Int) = w.pos.toInt - Int64.toInt 0) (ea : ∀ k : Nat, k < a.data.size → a.data[k]! = buf.data[(Int64.toInt 0).toNat + k]!)
    (c : closed { bitContainer := w.c, nBits := conv w.nb, out := a } o) : streamed s dst src o ∧ (o.data.size : Int) ≤ (dst.data.size : Int) + 2 * src.data.size + 16 := by
  have z : Int64.toInt 0 = 0 := rfl
  obtain ⟨w0, W⟩ := h
  have W : Writing (nats dst) (nats buf) w.c.toNat w.nb.toNat w.pos.toInt.toNat ((nats src).drop _) (lens s) s.actualTableLog.toNat := W
  rw [show (n.toInt + 4).toNat = 0 by omega, List.drop_zero] at W
  rw [z] at ha ea
  have e : nats a = (nats buf).take w.pos.toInt.toNat := by
    have := nb_part (s := 0) (e := w.pos.toInt.toNat) (by omega) (by omega) ea
    rwa [List.drop_zero, Nat.sub_zero] at this
  have c : nats o = nats a ++ bytes (put w.c.toNat (conv w.nb : UInt8).toNat 1 1) (((conv w.nb : UInt8).toNat + 8) / 8) := c
  rw [fencgo.conv64_8, Nat.mod_eq_of_lt (by omega), e] at c
  obtain ⟨r1, r2⟩ := W.close c
  exact ⟨r1, by rw [nats_len] at r2; omega⟩
theorem writing_clean {w : bitState} {a : Slice UInt8} (h : writing s dst buf w src n) (hn : (w.nb.toNat : Int) ≤ 51) : clean { bitContainer := w.c, nBits := conv w.nb, out := a } := by
  have e : (conv w.nb : UInt8).toNat = w.nb.toNat := by rw [fencgo.conv64_8]; omega
  exact ⟨by show (conv w.nb : UInt8).toNat ≤ 64; omega, by show w.c.toNat < 2 ^ (conv w.nb : UInt8).toNat; rw [e]; exact writing_waits h⟩
end streamgo
