import zstdgo.join
import Bridge.Num
/-! The tables that say what each code means, the table for RLE_Mode, and the predefined ones. -/
open Go2Lean Std.WP Bridge
namespace zstdgo
open Zstd.Dec (row codes part cell)
theorem packed_of {n a : UInt8} {s : UInt16} {b : UInt32} : packed ((conv n : UInt64) ||| (conv a : UInt64) <<< 8 ||| (conv s : UInt64) <<< 16 ||| (conv b : UInt64) <<< 32) n a s b := by
  have k : ∀ {x y : UInt64} {i : Nat}, i < 64 → x.toNat < 2 ^ i → y.toNat * 2 ^ i < 2 ^ 64 → (x ||| y <<< UInt64.ofNat i).toNat = x.toNat + 2 ^ i * y.toNat := by
    intro x y i hi hx hy
    rw [UInt64.toNat_or, shl _ _ hi, Nat.mod_eq_of_lt hy, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]; omega
  have c16 : (conv s : UInt64).toNat = s.toNat := by have := s.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
  have h1 := n.toNat_lt; have h2 := a.toNat_lt; have h3 := s.toNat_lt; have h4 := b.toNat_lt
  have e1 : ((conv n : UInt64) ||| (conv a : UInt64) <<< 8).toNat = _ := k (x := conv n) (y := conv a) (i := 8) (by decide) (by rw [conv8_64]; omega) (by rw [conv8_64]; omega)
  rw [conv8_64, conv8_64] at e1
  have e2 : ((conv n : UInt64) ||| (conv a : UInt64) <<< 8 ||| (conv s : UInt64) <<< 16).toNat = _ := k (y := conv s) (i := 16) (by decide) (by omega) (by rw [c16]; omega)
  rw [c16] at e2
  have e3 : ((conv n : UInt64) ||| (conv a : UInt64) <<< 8 ||| (conv s : UInt64) <<< 16 ||| (conv b : UInt64) <<< 32).toNat = _ := k (y := conv b) (i := 32) (by decide) (by omega) (by rw [conv32_64]; omega)
  rw [conv32_64] at e3
  show UInt64.toNat _ = _
  rw [e3, e2, e1]
theorem meant_of {t : Slice baseOffset} {c : UInt8} {r : UInt64} (h : packed r 0 t.data[(conv c : Int64).toInt.toNat]!.addBits 0 t.data[(conv c : Int64).toInt.toNat]!.baseLine) : meant t c r := by
  rw [conv8_i, Int.toNat_natCast] at h
  have h : _ = _ := h
  show _ = _
  rw [h]; show 0 + _ + 65536 * 0 + _ = _; omega
theorem in_len {t : Slice baseOffset} {c : UInt8} : t.len ≤ (conv c : Int64) ↔ t.data.size ≤ c.toNat := by rw [Int64.le_iff_toInt_le, len_int, conv8_i]; omega
theorem only_of {d : fseDecoder} {a : Slice UInt64} {r : UInt64} (hs : a.data.size = d.dt.data.size) (h5 : (d.dt.data.size : Int) = 512) (h : ∀ k : Nat, a.data[k]! = if k = (Int64.toInt 0).toNat then r else d.dt.data[k]!) :
    only { d with dt := a, actualTableLog := 0, maxBits := conv (r >>> 8) } r := by
  refine ⟨rfl, by dsimp only; omega, by dsimp only; rw [h]; exact ite_eq_left rfl, conv_byte r⟩
theorem means_size {i : UInt8} {t : Slice baseOffset} (h : means i t) : (t.data.size : Int) ≤ 256 := by
  rw [h.1]; unfold codes; split <;> decide
/-- The state for RLE_Mode. -/
theorem single_of {i v : UInt8} {t : Slice baseOffset} {r : UInt64} {d : fseDecoder} (h : means i t) (hv : (v.toNat : Int) < t.data.size) (m : meant t v r) (o : only d r) : single i v d := by
  obtain ⟨o1, o2, o3, o4⟩ := o
  obtain ⟨h1, h2⟩ := h
  have l : v.toNat < codes (part i.toNat) := by omega
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (Zstd.Dec.row_some _ _ l)
  have m : _ = _ := m
  have c := h2 _ _ hq
  rw [← m] at c
  have e : (d.dt.data.toList.map (·.toNat)).getD 0 0 = r.toNat := by
    have : 0 < d.dt.data.size := by omega
    rw [getElem!_pos d.dt.data 0 this] at o3
    simp [List.getD_eq_getElem?_getD, this, o3]
  have z : d.actualTableLog.toNat = 0 := by rw [o1]; rfl
  have x : r.toNat / 256 % 256 = q.2 := congrArg Zstd.Seq.Cell.extra c
  have w := Zstd.Dec.row_valid _ _ l _ hq
  refine ⟨z, ⟨q, hq, by rw [e]; exact c⟩, ⟨by simpa using o2, by omega⟩, fun u hu => ?_, ?_⟩
  · rw [z] at hu ⊢
    have : u = 0 := by omega
    subst this
    rw [e, c, o4, x]
    exact ⟨⟨Nat.le_refl 1, w⟩, Nat.le_refl _⟩
  · rw [o4, x]; revert w
    cases part i.toNat <;> simp <;> omega

/-! `fillBase`. -/
theorem sum_take {l : List UInt8} {i : Nat} (h : i < l.length) : ((l.take (i + 1)).map fun x => 2 ^ x.toNat).sum = ((l.take i).map fun x => 2 ^ x.toNat).sum + 2 ^ (l[i]).toNat := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; simp
theorem sum_le {l : List UInt8} (i : Nat) : ((l.take i).map fun x => 2 ^ x.toNat).sum ≤ (l.map fun x => 2 ^ x.toNat).sum := by
  conv => rhs; rw [← List.take_append_drop i l, List.map_append, List.sum_append]
  omega
theorem based_zero {b : UInt32} {bits : Slice UInt8} {d : Slice baseOffset} : based b bits d 0 := fun j h => absurd h (Nat.not_lt_zero j)
theorem next_zero {b : UInt32} {bits : Slice UInt8} : next b bits 0 b := by show _ = _ + _; simp [show (0 : Int64).toInt = 0 from rfl]
/-- What the sum leaves room for. -/
theorem next_lt {b base : UInt32} {bits : Slice UInt8} {i : Int64} (h : in31 b bits) (n : next b bits i base) (h0 : 0 ≤ i.toInt) (hi : i.toInt < bits.data.size) :
    base.toNat + 2 ^ (bits.data[i.toInt.toNat]!).toNat ≤ 2 ^ 31 ∧ (bits.data[i.toInt.toNat]!).toNat ≤ 30 := by
  have hj' : i.toInt.toNat < bits.data.size := by omega
  have hj : i.toInt.toNat < bits.data.toList.length := by rw [Array.length_toList]; exact hj'
  have n : _ = _ := n
  have a := sum_take hj; have c := sum_le (l := bits.data.toList) (i.toInt.toNat + 1)
  rw [getElem!_pos bits.data _ hj']
  have e : bits.data.toList[i.toInt.toNat] = bits.data[i.toInt.toNat] := by simp
  rw [e] at a
  have h1 := h.1
  exact ⟨by omega, h.2 _ (by simp)⟩
theorem no_panic {b base : UInt32} {bits : Slice UInt8} {i : Int64} (g : 2147483647 < base) (h : in31 b bits) (n : next b bits i base) (h0 : 0 ≤ i.toInt) (hi : i.toInt < bits.data.size) : False := by
  have := (next_lt h n h0 hi).1; have := Nat.two_pow_pos (bits.data[i.toInt.toNat]!).toNat
  have g := UInt32.lt_iff_toNat_lt.1 g
  have : (2147483647 : UInt32).toNat = 2147483647 := rfl
  omega
theorem succ_int {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (hi : i.toInt < n) (hn : n < 2 ^ 63) : (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
theorem next_succ {b base : UInt32} {bits : Slice UInt8} {i : Int64} (h : in31 b bits) (n : next b bits i base) (h0 : 0 ≤ i.toInt) (hi : i.toInt < bits.data.size) :
    next b bits (i + 1) (base + if (bits.data[i.toInt.toNat]!).toNat < 32 then (1 : UInt32) <<< UInt32.ofNat (bits.data[i.toInt.toNat]!).toNat else 0) := by
  obtain ⟨a, c⟩ := next_lt h n h0 hi
  have hj' : i.toInt.toNat < bits.data.size := by omega
  have n : _ = _ := n
  show _ = _
  rw [succ_int h0 hi bits.size_lt, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega, sum_take (by simpa using hj')]
  rw [getElem!_pos bits.data _ hj'] at a c ⊢
  rw [ite_eq_left (by omega), UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := bits.data[i.toInt.toNat].toNat) (by omega), Nat.mod_eq_of_lt (a := bits.data[i.toInt.toNat].toNat) (by omega),
    show (1 : UInt32).toNat = 1 from rfl, n]
  simp only [Array.getElem_toList]
  omega
theorem based_succ {b base : UInt32} {bits : Slice UInt8} {d e : Slice baseOffset} {i : Int64} (n : next b bits i base) (h0 : 0 ≤ i.toInt) (hi : i.toInt < bits.data.size) (g : based b bits d i)
    (h : ∀ k : Nat, e.data[k]! = if k = i.toInt.toNat then { baseLine := base, addBits := bits.data[i.toInt.toNat]! } else d.data[k]!) : based b bits e (i + 1) := by
  intro j hj
  rw [succ_int h0 hi bits.size_lt] at hj
  rw [h]
  by_cases q : j = i.toInt.toNat
  · subst q; rw [ite_eq_left rfl]; exact ⟨rfl, n⟩
  · rw [ite_eq_right q]; exact g j (by omega)
theorem each_of {b : UInt32} {bits : Slice UInt8} {d : Slice baseOffset} {i : Int64} (g : based b bits d i) (h : i.toInt = bits.data.size) : each b bits d := by
  intro j hj; exact g j (by rw [len_int] at hj; omega)

/-! The three tables. -/
/-- The number `m` of a row, and its extra bits `a`, are what the RFC says of code `c`. -/
def Row (i : UInt8) (c a m : Nat) : Prop := cell (part i.toNat) (256 * a + 4294967296 * m) = ⟨0, 0, ((row (part i.toNat) c).getD (0, 0)).2, ((row (part i.toNat) c).getD (0, 0)).1⟩
instance {i c a m} : Decidable (Row i c a m) := by unfold Row; exact inferInstance
theorem row_none {p : Zstd.Seq.Part} {c : Nat} (h : codes p ≤ c) : row p c = none := by
  cases p <;> simp only [codes] at h <;> unfold row <;> dsimp only
  · rw [ite_eq_right (by omega)]; exact List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  · rw [ite_eq_right (by omega)]; exact List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  · exact ite_eq_right (by omega)
theorem means_of {i : UInt8} {a r : Slice baseOffset} {b : UInt32} {bits : Slice UInt8} {k : Nat} (hs : a.data.size = codes (part i.toNat)) (e : each b bits r)
    (hk : k + bits.data.size = codes (part i.toNat))
    (h1 : ∀ j, j < k → Row i j (a.data[j]!).addBits.toNat (a.data[j]!).baseLine.toNat) (h2 : ∀ j, j < bits.data.size → a.data[k + j]! = r.data[j]!)
    (d : ∀ j, j < bits.data.size → Row i (k + j) (bits.data[j]!).toNat (b.toNat + ((bits.data.toList.take j).map fun x => 2 ^ x.toNat).sum)) : means i a := by
  refine ⟨hs, fun c q hq => ?_⟩
  have key : ∀ x y, Row i c x y → cell (part i.toNat) (256 * x + 4294967296 * y) = ⟨0, 0, q.2, q.1⟩ := fun x y h => by rw [h, hq]; rfl
  by_cases g : c < k
  · exact key _ _ (h1 c g)
  · by_cases g' : c < codes (part i.toNat)
    · obtain ⟨j, rfl⟩ : ∃ j, c = k + j := ⟨c - k, by omega⟩
      rw [h2 j (by omega)]
      obtain ⟨e1, e2⟩ := e j (by rw [len_int]; omega)
      rw [e1, e2]; exact key _ _ (d j (by omega))
    · rw [row_none (by omega)] at hq; cases hq
theorem plain_zero {t : Slice baseOffset} {f : UInt32} : plain t 0 f := fun j h => absurd h (Nat.not_lt_zero j)
theorem plain_succ {t u : Slice baseOffset} {f x : UInt32} {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (hi : i.toInt < n) (hn : n < 256) (g : plain t i f) (hx : x.toNat = i.toInt.toNat + f.toNat)
    (h : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { baseLine := x } else t.data[k]!) : plain u (i + 1) f := by
  intro j hj
  rw [succ_int h0 hi (by omega)] at hj
  rw [h]
  by_cases q : j = i.toInt.toNat
  · subst q; rw [ite_eq_left rfl]; exact ⟨rfl, hx⟩
  · rw [ite_eq_right q]; exact g j (by omega)
theorem conv_nat {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (hi : i.toInt < n) (hn : n < 256) : (conv i : UInt32).toNat = i.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize i.toInt = z at *
  simp; omega

theorem means_join {i : UInt8} {K : Int64} {tmp r a : Slice baseOffset} {b : UInt32} {bits : Slice UInt8} {l : List UInt8} {A B : Nat → Nat} (hb : bits.data.toList = l)
    (hs : (tmp.data.size : Int) = codes (part i.toNat)) (hl : K.toInt.toNat + l.length = codes (part i.toNat))
    (p : ∀ j, j < K.toInt.toNat → (tmp.data[j]!).addBits.toNat = A j ∧ (tmp.data[j]!).baseLine.toNat = B j) (e : each b bits r) (ha : a.data.size = tmp.data.size)
    (h : ∀ m : Nat, a.data[m]! = if K.toInt.toNat ≤ m ∧ m < (Int64.toInt tmp.len).toNat then r.data[m - K.toInt.toNat]! else tmp.data[m]!)
    (dp : ∀ j, j < K.toInt.toNat → Row i j (A j) (B j)) (d : ∀ j, j < l.length → Row i (K.toInt.toNat + j) (l[j]!).toNat (b.toNat + ((l.take j).map fun x => 2 ^ x.toNat).sum)) : means i a := by
  subst hb
  rw [Array.length_toList] at hl d
  refine means_of (k := K.toInt.toNat) (by omega) e hl (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · rw [h, ite_eq_right (by omega), (p j hj).1, (p j hj).2]; exact dp j hj
  · rw [h, len_int, ite_eq_left (by omega)]; congr 1; omega
  · have := d j hj
    rw [getElem!_pos bits.data j hj]; rw [getElem!_pos bits.data.toList j (by simpa using hj)] at this
    simpa using this
theorem plain_all {t : Slice baseOffset} {n K : Int64} {f : UInt32} (g : plain t n f) (h : ¬ n < K) (j : Nat) (hj : j < K.toInt.toNat) :
    (t.data[j]!).addBits.toNat = 0 ∧ (t.data[j]!).baseLine.toNat = j + f.toNat := by
  rw [Int64.lt_iff_toInt_lt] at h
  obtain ⟨a, b⟩ := g j (by omega)
  exact ⟨by rw [a]; rfl, b⟩
theorem means_ll {n : Int64} {tmp r a : Slice baseOffset} {bits : Slice UInt8} (hs : (tmp.data.size : Int) = 36) (g : plain tmp n 0) (hn : ¬ n < 16) (e : each 16 bits r) (ha : a.data.size = tmp.data.size)
    (h : ∀ m : Nat, a.data[m]! = if (Int64.toInt 16).toNat ≤ m ∧ m < (Int64.toInt tmp.len).toNat then r.data[m - (Int64.toInt 16).toNat]! else tmp.data[m]!)
    (hb : bits.data.toList = [1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) : means 0 a :=
  means_join hb hs rfl (plain_all g hn) e ha h (by decide +kernel) (by decide +kernel)
theorem means_ml {n : Int64} {tmp r a : Slice baseOffset} {bits : Slice UInt8} (hs : (tmp.data.size : Int) = 53) (g : plain tmp n 3) (hn : ¬ n < 32) (e : each 35 bits r) (ha : a.data.size = tmp.data.size)
    (h : ∀ m : Nat, a.data[m]! = if (Int64.toInt 32).toNat ≤ m ∧ m < (Int64.toInt tmp.len).toNat then r.data[m - (Int64.toInt 32).toNat]! else tmp.data[m]!)
    (hb : bits.data.toList = [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) : means 2 a :=
  means_join hb hs rfl (plain_all g hn) e ha h (by decide +kernel) (by decide +kernel)
/-- Code 0 has the number 0: go2lean's `make` gives zeros. -/
theorem means_of' {z tmp r a : Slice baseOffset} {bits : Slice UInt8} (hz : (z.data.size : Int) = Int64.toInt 31) (z0 : ∀ k : Nat, z.data[k]! = default) (hs : tmp.data.size = z.data.size)
    (g : ∀ k : Nat, tmp.data[k]! = if k = (Int64.toInt 1).toNat then { baseLine := 1, addBits := 1 } else z.data[k]!) (e : each 1 bits r) (ha : a.data.size = tmp.data.size)
    (h : ∀ m : Nat, a.data[m]! = if (Int64.toInt 2).toNat ≤ m ∧ m < (Int64.toInt tmp.len).toNat then r.data[m - (Int64.toInt 2).toNat]! else tmp.data[m]!)
    (hb : bits.data.toList = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]) : means 1 a := by
  refine means_join (A := fun j => j) (B := fun j => j) hb (by rw [hs, hz]; rfl) rfl (fun j hj => ?_) e ha h ?_ (by decide +kernel)
  · have : j < 2 := hj
    rw [g]
    match j, this with
    | 0, _ => rw [ite_eq_right (by decide), z0]; exact ⟨rfl, rfl⟩
    | 1, _ => rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩
  · decide +kernel
theorem in31_of {b : UInt32} {bits : Slice UInt8} {l : List UInt8} (hb : bits.data.toList = l) (h : b.toNat + (l.map fun x => 2 ^ x.toNat).sum ≤ 2 ^ 31 ∧ ∀ x ∈ l, x.toNat ≤ 30) : in31 b bits := by
  subst hb; exact h

theorem conv_add3 {i : Int64} (h0 : 0 ≤ i.toInt) (hi : i.toInt < 32) : ((conv i : UInt32) + 3).toNat = i.toInt.toNat + (3 : UInt32).toNat := by
  have := conv_nat (n := 32) h0 hi (by decide)
  rw [UInt32.toNat_add, this]; have e : (3 : UInt32).toNat = 3 := rfl
  omega

theorem list_int {α : Type} {l : List α} {h : l.length < 2 ^ 63} : ((Slice.ofList l h).data.size : Int) = l.length := by simp [Slice.ofList]

/-! The words. -/
theorem full_new {h : (List.replicate 53 (0 : UInt64)).length < 2 ^ 63} : full (Slice.ofList (List.replicate 53 0) h) := by show Array.size _ = _; simp [Slice.ofList]
theorem full_int {x : Slice UInt64} (h : full x) : (x.data.size : Int) = 53 := by have h : _ = _ := h; omega
theorem full_of {x y : Slice UInt64} (h : full x) (e : y.data.size = x.data.size) : full y := e.trans h
theorem means_53 {i : UInt8} {t : Slice baseOffset} (h : means i t) : t.data.size ≤ 53 := by
  rw [h.1]; unfold codes; split <;> decide
theorem pred_int {j : Int64} (h1 : 0 < j) : (j - 1).toInt = j.toInt - 1 := by
  have h1 : 0 < j.toInt := Int64.lt_iff_toInt_lt.1 h1
  have := j.toInt_lt
  rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
theorem upto_zero {i : UInt8} {x : Slice UInt64} : upto i x 0 := fun c _ h => absurd h (Nat.not_lt_zero c)
theorem word_of {i : UInt8} {t : Slice baseOffset} {k : Nat} {r : UInt64} (h : means i t) (p : packed r 0 (t.data[k]!).addBits 0 (t.data[k]!).baseLine) :
    ∀ q, row (part i.toNat) k = some q → cell (part i.toNat) r.toNat = ⟨0, 0, q.2, q.1⟩ := by
  intro q hq
  have p : _ = _ := p
  rw [← h.2 k q hq, p]; congr 1; show 0 + _ + 65536 * 0 + _ = _; omega
theorem upto_succ {i : UInt8} {t : Slice baseOffset} {x y : Slice UInt64} {j : Int64} {r : UInt64} {n : Nat} (h : means i t) (h0 : 0 ≤ j.toInt) (hj : j.toInt < n) (hn : n < 2 ^ 63) (g : upto i x j)
    (hx : (x.data.size : Int) = 53) (hj' : j.toInt < 53) (p : packed r 0 (t.data[j.toInt.toNat]!).addBits 0 (t.data[j.toInt.toNat]!).baseLine) (hs : y.data.size = x.data.size)
    (e : ∀ k : Nat, y.data[k]! = if k = j.toInt.toNat then r else x.data[k]!) : upto i y (j + 1) := by
  intro c q hc hq
  rw [succ_int h0 hj hn] at hc
  have get : ∀ {z : Slice UInt64}, c < z.data.size → (z.data.toList.map (·.toNat)).getD c 0 = (z.data[c]!).toNat := fun {z} l => by simp [List.getD_eq_getElem?_getD, l]
  rw [get (by omega), e]
  by_cases v : c = j.toInt.toNat
  · subst v; rw [ite_eq_left rfl]; exact word_of h p q hq
  · rw [ite_eq_right v, ← get (by omega)]; exact g c q (by omega) hq
theorem rows_of {i : UInt8} {t : Slice baseOffset} {x : Slice UInt64} {j : Int64} (h : means i t) (g : upto i x j) (e : j.toInt = t.data.size) : rows i x := by
  intro c q hq
  by_cases l : c < codes (part i.toNat)
  · exact g c q (by rw [e, h.1]; omega) hq
  · rw [row_none (by omega)] at hq; cases hq
/-- The extra bits never get fewer. -/
theorem no_less {i : UInt8} {t : Slice baseOffset} {j : Int64} (h : means i t) (h1 : 0 < j) (hj : j.toInt < t.data.size) : ¬ (t.data[j.toInt.toNat]!).addBits < (t.data[(j - 1).toInt.toNat]!).addBits := by
  have h1 : 0 < j.toInt := Int64.lt_iff_toInt_lt.1 h1
  have hz := h.1
  have e : (j - 1).toInt = j.toInt - 1 := by
    have := j.toInt_lt
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  have k : ∀ c, c < codes (part i.toNat) → (t.data[c]!).addBits.toNat = ((row (part i.toNat) c).getD (0, 0)).2 := fun c hc => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (Zstd.Dec.row_some _ _ hc)
    have := congrArg Zstd.Seq.Cell.extra (h.2 c q hq)
    simp only [cell] at this
    rw [hq]; show _ = q.2
    rw [← this]; have := (t.data[c]!).addBits.toNat_lt; omega
  have m := Zstd.Dec.row_mono (part i.toNat) j.toInt.toNat (by omega) (j - 1).toInt.toNat (by omega)
  rw [← k _ (by omega), ← k _ (by omega)] at m
  rw [UInt8.lt_iff_toNat_lt]; omega
/-! The predefined tables. -/
theorem same_size {α : Type} {n : Nat} {a : α} {h : (List.replicate n a).length < 2 ^ 63} : (Slice.ofList (List.replicate n a) h).data.size = n := by simp [Slice.ofList]
/-- What `copy` leaves in `norm`. -/
theorem norm_of {z b c : Slice Int16} {l : List Int16} (hz : z.data.size = 256) (hb : b.data.size = z.data.size) (h : ∀ k : Nat, k < z.data.size → b.data[k]! = if k < c.data.size then c.data[k]! else z.data[k]!)
    (hc : c.data.toList = l) (hl : l.length ≤ 256) : b.data.toList.take l.length = l := by
  subst hc
  rw [Array.length_toList] at hl ⊢
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    have h2 : k < c.data.size := by simpa using h2
    have := h k (by omega)
    rw [ite_eq_left h2, getElem!_pos b.data k (by omega), getElem!_pos c.data k h2] at this
    simpa using this
theorem pre_valid {b : Slice Int16} {l : List Int16} {n : UInt16} {g : UInt8} (hb : b.data.size = 256) (h : b.data.toList.take l.length = l) (hl : n.toNat = l.length)
    (d : 5 ≤ g.toNat ∧ g.toNat ≤ 9 ∧ l.length ≤ 256 ∧ (l.all fun p => decide (-1 ≤ p.toInt)) = true ∧ (l.map fun p => if p.toInt = -1 then 1 else p.toInt.toNat).sum = 2 ^ g.toNat) : valid b n g := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨d1, d2, by omega, hb, ?_, ?_⟩ <;> rw [hl, h]
  · intro p hp; exact of_decide_eq_true (List.all_eq_true.1 d4 p hp)
  · exact d5
theorem pre_good {i : UInt8} {d : fseDecoder} {o : Option fseDecoder} {x : symbolExt} {a : Option Err} (k : a = none → (¬ o = none ∧ kept d (o.getD default)) ∧ ((o.getD default).dt.data.size : Int) = 512)
    (e : a = none) (t : a = none → table (o.getD default) x ∧ most (o.getD default) x) (r : rows i x) (v : valid d.norm d.symbolLen d.actualTableLog)
    (n : known i d.symbolLen) : good i (o.getD default) := good_of v n r (t e).1 (t e).2 (k e).1.2 (k e).2
theorem pre_standard {i : UInt8} {d : fseDecoder} {o : Option fseDecoder} {a : Option Err} {l : List Int16} (k : a = none → (¬ o = none ∧ kept d (o.getD default)) ∧ ((o.getD default).dt.data.size : Int) = 512)
    (e : a = none) (h : d.norm.data.toList.take l.length = l) (hl : d.symbolLen.toNat = l.length)
    (s : d.actualTableLog.toNat = (Zstd.Dec.default' (Zstd.Dec.part i.toNat)).1 ∧ l.map (·.toInt) = (Zstd.Dec.default' (Zstd.Dec.part i.toNat)).2) : standard i (o.getD default) := by
  obtain ⟨k1, k2, k3⟩ := (k e).1.2
  refine ⟨by rw [k2]; exact s.1, ?_⟩
  rw [k3, k1, hl, ← List.map_take, h]; exact s.2
end zstdgo
