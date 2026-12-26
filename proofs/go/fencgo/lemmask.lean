import fencgo.lemmasm
import Bridge.WrittenFacts
/-! What huff0's `appendHeader` needs: the weights, their histogram, and the two forms of a header. -/
open Go2Lean Bridge Zstd.Written
namespace fencgo
variable {c : huffTable} {l : UInt8} {n : UInt16} {w w' a b out op dst : Slice UInt8} {hist h' : Slice UInt32} {i j m : UInt8} {k0 k : Int64} {most : UInt32} {d e v r : huffScratch} {f g q : Scratch}
/-! ### Numbers -/
/-- Go's `maxSymbolValue`. -/
local macro "top(" n:term ")" : term => `((conv ($n - 1) : UInt8))
theorem fits.nums (h : fits c l n) : 1 ≤ l.toNat ∧ l.toNat ≤ 11 ∧ 2 ≤ n.toNat ∧ n.toNat ≤ 256 ∧ n.toNat ≤ c.data.size ∧ top(n).toNat = n.toNat - 1 := by
  obtain ⟨a, b, c, d, e, -⟩ := h
  have : (n - 1).toNat = n.toNat - 1 := UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 (by show 1 ≤ _; omega))
  exact ⟨a, b, c, d, e, by rw [conv16_8, this]; omega⟩
theorem conv8_16 (x : UInt8) : (conv x : UInt16).toNat = x.toNat := by
  have := x.toNat_lt; show (UInt16.ofInt (x.toNat : Int)).toNat = _; simp [UInt16.ofInt]; omega
theorem next8 (h : i < j) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt8.lt_iff_toNat_lt] at h; have := j.toNat_lt; rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
theorem even {k : Nat} : (k : Int).tmod 2 = 0 ↔ k % 2 = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
theorem at8 (x : UInt8) : (conv x : Int64).toInt.toNat = x.toNat := byte_i x
/-! ### The functions that write back a copy -/
theorem finished_of {m : UInt8} {x : Int64} : finished f { f with maxCount := x, symbolLen := conv m + 1, clearCount := decide ¬x = 0 } m x := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have := m.toNat_lt; show (conv m + 1 : UInt16).toNat = _
  rw [UInt16.toNat_add, conv8_16]; show (_ + 1) % 65536 = _; omega
theorem holding.lt (o : holding f g hist k) (h0 : 0 ≤ k.toInt) (lt : k < hist.len) (hs : (hist.data.size : Int) = hist.len.toInt) (hh : (hist.data.size : Int) = 256) : k.toInt < (g.count.data.size : Int) := by
  have := (encgo.up_int lt h0).2; have := o.1; omega
theorem holding.next (o : holding f g hist k) (h0 : 0 ≤ k.toInt) (lt : k < hist.len) (hs : h'.data.size = g.count.data.size) (e : ∀ j : Nat, h'.data[j]! = if j = k.toInt.toNat then hist.data[k.toInt.toNat]! else g.count.data[j]!) :
    holding f { g with count := h' } hist (k + 1) := by
  have q := encgo.up_int lt h0
  refine ⟨hs.trans o.1, fun j hj => ?_, o.2.2⟩
  show h'.data[j]! = _
  rw [e]; split
  · rename_i x; rw [x]
  · exact o.2.1 j (by omega)
theorem holding.done (o : holding f g hist k) (lt : ¬ k < hist.len) (h1 : k.toInt ≤ hist.len.toInt) (hs : (hist.data.size : Int) = hist.len.toInt) (hh : (hist.data.size : Int) = 256) : holds f g hist := by
  rw [Int64.lt_iff_toInt_lt] at lt
  exact ⟨o.1, fun j hj => o.2.1 j (by omega), o.2.2⟩
theorem restoring.lt (o : restoring d e a k) (h0 : 0 ≤ k.toInt) (lt : k < a.len) (hs : (a.data.size : Int) = a.len.toInt) (ha : (a.data.size : Int) ≤ 256) (hh : (d.huffWeight.data.size : Int) = 256) : k.toInt < (e.huffWeight.data.size : Int) := by
  have := (encgo.up_int lt h0).2; have := o.1; omega
theorem restoring.next (o : restoring d e a k) (h0 : 0 ≤ k.toInt) (lt : k < a.len) (hs : w.data.size = e.huffWeight.data.size) (g : ∀ j : Nat, w.data[j]! = if j = k.toInt.toNat then a.data[k.toInt.toNat]! else e.huffWeight.data[j]!) :
    restoring d { e with huffWeight := w } a (k + 1) := by
  have q := encgo.up_int lt h0
  refine ⟨hs.trans o.1, fun j => ?_, o.2.2⟩
  show w.data[j]! = _
  rw [g, o.2.1]
  by_cases x : j = k.toInt.toNat
  · rw [ite_eq_left x, ite_eq_left (by omega), x]
  · rw [ite_eq_right x]
    by_cases y : j < k.toInt.toNat
    · rw [ite_eq_left y, ite_eq_left (by omega)]
    · rw [ite_eq_right y, ite_eq_right (by omega)]
theorem restoring.done (o : restoring d e a k) (lt : ¬ k < a.len) (h1 : k.toInt ≤ a.len.toInt) (hs : (a.data.size : Int) = a.len.toInt) : restored d e a := by
  rw [Int64.lt_iff_toInt_lt] at lt
  have : k.toInt.toNat = a.data.size := by omega
  obtain ⟨o1, o2, o3⟩ := o
  rw [this] at o2
  exact ⟨o1, o2, o3⟩
/-! ### Indices and counters -/
theorem others.refl : others d d := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem others.weights (h : others d e) : others d { e with huffWeight := w } := h
theorem no_header : ¬ errIncompressible = none := nofun
theorem tallied.size (h : tallied hist w i) : (hist.data.size : Int) = 256 := Int.ofNat_inj.2 h.1
theorem emptied.lt (h : emptied hist k) (lt : k < 16) : k.toInt < (hist.data.size : Int) := by
  have := h.1; rw [Int64.lt_iff_toInt_lt] at lt; have lt : k.toInt < 16 := lt; omega
theorem tallied.lt (h : tallied hist w i) (lt : k < 16) : k.toInt < (hist.data.size : Int) := by
  have := h.1; rw [Int64.lt_iff_toInt_lt] at lt; have lt : k.toInt < 16 := lt; omega
theorem byte0 (x : UInt8) : 0 ≤ (conv x : Int64).toInt := by rw [conv8_i]; omega
theorem word0 (x : UInt16) : 0 ≤ (conv x : Int64).toInt := by rw [conv16_i]; omega
theorem at_weight (h : able d) (x : UInt8) : (conv x : Int64).toInt < (d.huffWeight.data.size : Int) := by have := x.toNat_lt; have := h.1; rw [conv8_i]; omega
theorem at_code (h : fits c l n) (lt : j < top(n)) : (conv j : Int64).toInt < (c.data.size : Int) := by
  have := h.nums; rw [UInt8.lt_iff_toNat_lt] at lt; rw [conv8_i]; omega
theorem at_bits (h : fits c l n) (g : converts b l i) (lt : i < l + 1) : (conv i : Int64).toInt < (b.data.size : Int) := by
  have := h.nums; have := g.1; rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_add] at lt; have lt : i.toNat < (l.toNat + 1) % 256 := lt; rw [conv8_i]; omega
theorem size_le (h : (a.data.size : Int) = (i.toNat : Int)) : (a.data.size : Int) ≤ 255 ∧ (a.data.size : Int) ≤ 256 := by have := i.toNat_lt; omega
theorem bits_count (h : fits c l n) (lt : i < l + 1) : (((l.toNat : Int) + 1) - ((i + 1).toNat : Int)).toNat < (((l.toNat : Int) + 1) - (i.toNat : Int)).toNat ∧ ((i + 1).toNat : Int) ≤ (l.toNat : Int) + 1 ∧ 1 ≤ ((i + 1).toNat : Int) := by
  have := h.nums; rw [next8 lt]; rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_add] at lt; have lt : i.toNat < (l.toNat + 1) % 256 := lt; omega
theorem code_count (lt : i < j) : ((j.toNat : Int) - ((i + 1).toNat : Int)).toNat < ((j.toNat : Int) - (i.toNat : Int)).toNat ∧ ((i + 1).toNat : Int) ≤ (j.toNat : Int) := by
  rw [next8 lt]; rw [UInt8.lt_iff_toNat_lt] at lt; omega
section
variable {x : UInt16} (lt : x < (conv j : UInt16))
include lt
theorem word_next : (x + 1).toNat = x.toNat + 1 ∧ (x + 2).toNat = x.toNat + 2 ∧ x.toNat < j.toNat := by
  have := j.toNat_lt; rw [UInt16.lt_iff_toNat_lt, conv8_16] at lt
  refine ⟨?_, ?_, lt⟩ <;> rw [UInt16.toNat_add]
  · show (_ + 1) % 65536 = _; omega
  · show (_ + 2) % 65536 = _; omega
theorem at_pair (h : able d) (hs : w.data.size = d.huffWeight.data.size) : (conv x : Int64).toInt < (w.data.size : Int) ∧ (conv (x + 1) : Int64).toInt < (w.data.size : Int) := by
  have := word_next lt; have := h.1; have := j.toNat_lt; rw [conv16_i, conv16_i]; omega
theorem pair_count (ev : ((x.toNat : Int)).tmod 2 = 0) : (((j.toNat : Int) + 1) - ((x + 2).toNat : Int)).toNat < (((j.toNat : Int) + 1) - (x.toNat : Int)).toNat ∧ ((x + 2).toNat : Int) ≤ (j.toNat : Int) + 1 ∧ (((x + 2).toNat : Int)).tmod 2 = 0 := by
  have := word_next lt; rw [even] at ev ⊢; omega
end
theorem grow (h : (dst.data.size : Int) < 35184372088832) : dst.data.size + 1 < 9223372036854775808 := by omega
theorem grow_by (h : (dst.data.size : Int) < 35184372088832) (h1 : op.data.size = dst.data.size + 1) {x : Option Err} (t : (x.isNone && decide (b.len < (conv (n >>> 1) : Int64))) = true) : op.data.size + b.data.size < 9223372036854775808 := by
  rw [Bool.and_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, len_int, conv16_i] at t
  have := (n >>> 1).toNat_lt; omega
theorem packed.grow {x : UInt16} (h : (dst.data.size : Int) < 35184372088832) (p : packed dst op w i x) : op.data.size + 1 < 9223372036854775808 := by
  have p : nats op = nats dst ++ (127 + i.toNat) :: pairs (((nats w).take i.toNat).take x.toNat) := p
  have q := congrArg List.length p
  have := i.toNat_lt
  have s := List.length_take_le x.toNat ((nats w).take i.toNat)
  have s' := List.length_take_le' x.toNat ((nats w).take i.toNat)
  have s'' := List.length_take_le i.toNat (nats w)
  simp only [List.length_append, List.length_cons, pairs_length, List.length_map, Array.length_toList] at q
  omega
/-! ### The weight of a code -/
theorem weight_le {l x : Nat} (h : l ≤ 11) : weight l x ≤ 11 := by unfold weight; split <;> omega
theorem converts_start {p} (hs : a.data.size = (Slice.ofList (List.replicate 12 (0 : UInt8)) p).data.size)
    (e : ∀ k : Nat, a.data[k]! = if k = (Int64.toInt 0).toNat then 0 else (Slice.ofList (List.replicate 12 (0 : UInt8)) p).data[k]!) : converts a l 1 := by
  refine ⟨hs.trans rfl, fun k hk => ?_⟩
  obtain rfl : k = 0 := by have : k < 1 := hk; omega
  rw [e, ite_eq_left (show 0 = (Int64.toInt 0).toNat from rfl)]; rfl
theorem converts_next (h : fits c l n) (g : converts b l i) (h1 : 1 ≤ (i.toNat : Int)) (lt : i < l + 1) (hs : a.data.size = b.data.size)
    (e : ∀ k : Nat, a.data[k]! = if k = (conv i : Int64).toInt.toNat then l + 1 - i else b.data[k]!) : converts a l (i + 1) := by
  obtain ⟨l1, l2, -⟩ := h.nums
  have hl : (l + 1).toNat = l.toNat + 1 := by rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
  refine ⟨hs.trans g.1, fun k hk => ?_⟩
  rw [next8 lt] at hk; rw [e, at8]
  have le := UInt8.lt_iff_toNat_lt.1 lt
  by_cases x : k = i.toNat
  · rw [ite_eq_left x, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by omega)), hl, x]; unfold weight; rw [ite_eq_right (by omega)]
  · rw [ite_eq_right x]; exact g.2 k (by omega)
/-- What Go looks up for symbol `k`. -/
theorem value_of (h : fits c l n) (g : converts b l i) (en : ¬ i < l + 1) {k : Nat} (hk : k < n.toNat) :
    (b.data[(conv (c.data[k]!).nBits : Int64).toInt.toNat]! &&& 15).toNat = weight l.toNat (c.data[k]!).nBits.toNat := by
  obtain ⟨l1, l2, -⟩ := h.nums
  have hl : (l + 1).toNat = l.toNat + 1 := by rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
  have y := h.2.2.2.2.2 k hk
  rw [UInt8.lt_iff_toNat_lt, hl] at en
  rw [UInt8.toNat_and, at8, g.2 _ (by omega), show (15 : UInt8).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := weight_le (x := (c.data[k]!).nBits.toNat) l2; omega
theorem code_lt (h : fits c l n) (g : converts b l i) (lt : j < top(n)) : (conv (c.data[(conv j : Int64).toInt.toNat]!).nBits : Int64).toInt < (b.data.size : Int) := by
  obtain ⟨l1, l2, _, _, _, t⟩ := h.nums
  rw [UInt8.lt_iff_toNat_lt] at lt
  have y := h.2.2.2.2.2 j.toNat (by omega)
  have := g.1
  rw [conv8_i, at8]; omega
/-! ### The weights and their histogram -/
theorem emptied_start (h : (hist.data.size : Int) = 256) : emptied hist 0 := ⟨by omega, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
theorem emptied_next (h : emptied hist k) (lt : k < 16) (h0 : 0 ≤ k.toInt) (hs : h'.data.size = hist.data.size) (e : ∀ j : Nat, h'.data[j]! = if j = k.toInt.toNat then 0 else hist.data[j]!) : emptied h' (k + 1) := by
  have q := encgo.up_int lt h0
  refine ⟨hs.trans h.1, fun j hj => ?_⟩
  rw [e]; split
  · rfl
  · exact h.2 j (by omega)
theorem weighed_start : weighed c l w 0 := fun k hk => absurd hk (Nat.not_lt_zero k)
theorem end16 (h : ¬ k < 16) (h1 : k.toInt ≤ Int64.toInt 16) : k.toInt = 16 := by
  rw [Int64.lt_iff_toInt_lt] at h; have : Int64.toInt 16 = 16 := rfl; omega
theorem tallied_start (h : emptied hist k) (en : ¬ k < 16) (h1 : k.toInt ≤ Int64.toInt 16) : tallied hist w 0 := by
  have := end16 en h1
  exact ⟨h.1, fun j hj => by rw [h.2 j (by omega)]; rfl⟩
theorem take_next {k : Nat} (h : k < w.data.size) : (nats w).take (k + 1) = (nats w).take k ++ [(w.data[k]!).toNat] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]; simp [h]
theorem take_same {N : Nat} (hs : w'.data.size = w.data.size) (e : ∀ k, k < N → w'.data[k]! = w.data[k]!) : (nats w').take N = (nats w).take N := by
  apply List.ext_getElem
  · simp [hs]
  intro k h1 h2
  have h1 : k < N ∧ k < w'.data.size := by simpa [Nat.lt_min] using h1
  have := e k h1.1
  rw [getElem!_pos w'.data k h1.2, getElem!_pos w.data k (by omega)] at this
  simp [this]
section
variable (h : fits c l n) (cv : converts b l i) (en : ¬ i < l + 1) (lt : j < top(n)) (sz : w.data.size = 256) (hw : w'.data.size = w.data.size)
  (ew : ∀ k : Nat, w'.data[k]! = if k = (conv j : Int64).toInt.toNat then b.data[(conv (c.data[(conv j : Int64).toInt.toNat]!).nBits : Int64).toInt.toNat]! &&& 15 else w.data[k]!)
include h cv en lt
theorem hist_lt (t : tallied hist w j) : (conv (b.data[(conv (c.data[(conv j : Int64).toInt.toNat]!).nBits : Int64).toInt.toNat]! &&& 15) : Int64).toInt < (hist.data.size : Int) := by
  obtain ⟨l1, l2, _, _, _, tp⟩ := h.nums
  rw [UInt8.lt_iff_toNat_lt] at lt
  have vl := value_of (k := j.toNat) h cv en (by omega)
  rw [conv8_i, at8 j, vl, t.1]
  have := weight_le (x := (c.data[j.toNat]!).nBits.toNat) l2; omega
include ew
theorem weighed_next (o : weighed c l w j) : weighed c l w' (j + 1) := by
  obtain ⟨_, _, _, _, _, tp⟩ := h.nums
  intro k hk
  rw [next8 lt] at hk
  rw [UInt8.lt_iff_toNat_lt] at lt
  rw [ew, at8]; split
  · rename_i x; subst x; exact value_of h cv en (by omega)
  · exact o k (by omega)
include hw sz
theorem tallied_next (t : tallied hist w j) (hs : h'.data.size = hist.data.size)
    (eh : ∀ k : Nat, h'.data[k]! = if k = (conv (b.data[(conv (c.data[(conv j : Int64).toInt.toNat]!).nBits : Int64).toInt.toNat]! &&& 15) : Int64).toInt.toNat then
      hist.data[(conv (b.data[(conv (c.data[(conv j : Int64).toInt.toNat]!).nBits : Int64).toInt.toNat]! &&& 15) : Int64).toInt.toNat]! + 1 else hist.data[k]!) : tallied h' w' (j + 1) := by
  obtain ⟨l1, l2, _, _, _, tp⟩ := h.nums
  have nx := next8 lt
  rw [UInt8.lt_iff_toNat_lt] at lt
  have vl := value_of (k := j.toNat) h cv en (by omega)
  have x := ew j.toNat
  rw [at8 j] at x eh; rw [ite_eq_left rfl] at x
  rw [← x] at eh vl
  rw [at8] at eh
  have hj : (w'.data[j.toNat]!).toNat < 16 := by have := weight_le (x := (c.data[j.toNat]!).nBits.toNat) l2; omega
  refine ⟨hs.trans t.1, fun k hk => ?_⟩
  rw [nx, take_next (by omega), take_same hw fun k hk => by rw [ew, at8, ite_eq_right (by omega)], List.count_append, List.count_singleton, eh]
  have cnt : (hist.data[k]!).toNat = ((nats w).take j.toNat).count k := t.2 k hk
  by_cases y : k = (w'.data[j.toNat]!).toNat
  · rw [ite_eq_left y, ← y, UInt32.toNat_add, cnt]
    have := List.count_le_length (a := k) (l := (nats w).take j.toNat)
    have := Nat.le_trans this (List.length_take_le ..); have := j.toNat_lt
    simp only [beq_self_eq_true, ite_true]; show (_ + 1) % 2 ^ 32 = _; omega
  · rw [ite_eq_right y, cnt]; simp [Ne.symm y]
end
/-! ### The symbol that is last, and the highest count -/
theorem topped_start : topped hist 0 0 0 := ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k _ hk => absurd hk (Nat.not_lt_zero k), fun h => absurd rfl h⟩
section
variable (t : topped hist k m most) (lt : k < 16) (h0 : 0 ≤ k.toInt)
include t lt h0
theorem topped_none (z : hist.data[k.toInt.toNat]! = 0) : topped hist (k + 1) m most := by
  have q := encgo.up_int lt h0
  obtain ⟨t1, t2, t3⟩ := t
  refine ⟨fun x hx => ?_, fun x hm hx => ?_, fun ne => ?_⟩
  · by_cases y : x = k.toInt.toNat
    · rw [y, z]; exact UInt32.le_iff_toNat_le.2 (Nat.zero_le _)
    · exact t1 x (by omega)
  · by_cases y : x = k.toInt.toNat
    · rw [y, z]
    · exact t2 x hm (by omega)
  · obtain ⟨a, b, x, c, d⟩ := t3 ne; exact ⟨by omega, b, x, by omega, d⟩
omit t in
theorem byte_small : (conv k : UInt8).toNat = k.toInt.toNat := by
  have q := (encgo.up_int lt h0).2; have : Int64.toInt 16 = 16 := rfl
  exact convi_8 h0 (by omega)
theorem topped_more (z : ¬ hist.data[k.toInt.toNat]! = 0) (hi : most < hist.data[k.toInt.toNat]!) : topped hist (k + 1) (conv k) hist.data[k.toInt.toNat]! := by
  have q := encgo.up_int lt h0; have s := byte_small lt h0
  obtain ⟨t1, t2, t3⟩ := t
  refine ⟨fun x hx => ?_, fun x hm hx => by omega, fun ne => ⟨by omega, by rw [s]; exact z, k.toInt.toNat, by omega, rfl⟩⟩
  by_cases y : x = k.toInt.toNat
  · rw [y]; exact UInt32.le_refl _
  · exact UInt32.le_of_lt (UInt32.lt_of_le_of_lt (t1 x (by omega)) hi)
theorem topped_less (z : ¬ hist.data[k.toInt.toNat]! = 0) (hi : ¬ most < hist.data[k.toInt.toNat]!) : topped hist (k + 1) (conv k) most := by
  have q := encgo.up_int lt h0; have s := byte_small lt h0
  obtain ⟨t1, t2, t3⟩ := t
  refine ⟨fun x hx => ?_, fun x hm hx => by omega, fun ne => ?_⟩
  · by_cases y : x = k.toInt.toNat
    · rw [y]; exact UInt32.not_lt.1 hi
    · exact t1 x (by omega)
  · obtain ⟨a, b, x, c, d⟩ := t3 ne; exact ⟨by omega, by rw [s]; exact z, x, by omega, d⟩
end
/-! ### The call of `Compress` -/
theorem able.some (h : able d) : ¬ d.fse = none ∧ ((d.fse.getD default).count.data.size : Int) = 256 ∧ ((d.fse.getD default).norm.data.size : Int) = 256 ∧ (d.huffWeight.data.size : Int) = 256 := by
  obtain ⟨a, f, b, c, d⟩ := h; rw [b]; exact ⟨nofun, by show (f.count.data.size : Int) = _; omega, by show (f.norm.data.size : Int) = _; omega, by omega⟩
theorem able.size (h : able d) : d.huffWeight.data.size = 256 := h.1
theorem at_top (h : fits c l n) (en : ¬ i < top(n)) (le : (i.toNat : Int) ≤ (top(n).toNat : Int)) : i.toNat = n.toNat - 1 := by
  have := h.nums; rw [UInt8.lt_iff_toNat_lt] at en; omega
theorem front_nats {N : Nat} (s : starts w a) (ha : (a.data.size : Int) = (N : Int)) (hN : N ≤ w.data.size) : nats a = (nats w).take N := by
  apply List.ext_getElem
  · simp; omega
  intro k h1 h2
  have h1 : k < a.data.size := by simpa using h1
  have := s k h1
  rw [getElem!_pos a.data k h1, getElem!_pos w.data k (by omega)] at this
  simp [this]
theorem small_weights (h : fits c l n) (o : weighed c l w i) : ∀ v ∈ (nats w).take i.toNat, v ≤ 11 := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hk : k < i.toNat ∧ k < w.data.size := by simpa [Nat.lt_min] using hk
  have := o k hk.1
  rw [getElem!_pos w.data k hk.2] at this
  have x := weight_le (x := (c.data[k]!).nBits.toNat) h.nums.2.1
  simp only [List.getElem_take, List.getElem_map, Array.getElem_toList]; omega
theorem gathered_of (h : fits c l n) (o : weighed c l d.huffWeight i) (t : tallied hist d.huffWeight i) (en : ¬ i < top(n)) (le : (i.toNat : Int) ≤ (top(n).toNat : Int)) (b : able d)
    (tp : topped hist k m most) (ek : ¬ k < 16) (h1 : k.toInt ≤ Int64.toInt 16) (two : 2 ≤ top(n)) (hh : holds (d.fse.getD default) f hist) (fi : finished f g m (conv most))
    (s : starts d.huffWeight a) (ha : (a.data.size : Int) = (top(n).toNat : Int)) : gathered { g with TableLog := 6 } a := by
  have hi := at_top h en le
  have b' := b.some
  obtain ⟨_, _, n1, n2, _, tn⟩ := h.nums
  have e16 := end16 ek h1
  rw [UInt8.le_iff_toNat_le] at two; have two : 2 ≤ top(n).toNat := two
  have ea : nats a = (nats d.huffWeight).take i.toNat := front_nats s (by omega) (by omega)
  have sm := small_weights h o
  obtain ⟨t0, t1⟩ := t
  have t1 : ∀ k, k < 16 → (hist.data[k]!).toNat = (nats a).count k := by rw [ea]; exact t1
  rw [← ea] at sm
  obtain ⟨p1, p2, p3⟩ := tp
  rw [e16] at p1 p2 p3
  have p1 : ∀ k, k < 16 → hist.data[k]! ≤ most := p1
  have p2 : ∀ k, m.toNat < k → k < 16 → hist.data[k]! = 0 := p2
  have used {v : Nat} (hv : v ∈ nats a) : v < 16 ∧ hist.data[v]! ≠ 0 := by
    have := sm v hv
    exact ⟨by omega, fun z => by have := t1 v (by omega); rw [z] at this; exact Nat.ne_of_gt (List.count_pos_iff.2 hv) this.symm⟩
  have la : (nats a).length = a.data.size := by simp
  obtain ⟨x, hx⟩ : ∃ x, x ∈ nats a := List.exists_mem_of_length_pos (by omega)
  have ne : most ≠ 0 := fun z => by
    have := p1 x (used hx).1; rw [z, UInt32.le_iff_toNat_le] at this
    exact (used hx).2 (UInt32.toNat_inj.1 (Nat.le_zero.1 this))
  obtain ⟨m1, m2, y, y1, y2⟩ := p3 ne
  have m1 : m.toNat < 16 := m1
  have mm : (nats a).count m.toNat ≠ 0 := by rw [← t1 _ m1]; exact fun z => m2 (UInt32.toNat_inj.1 z)
  have m11 := sm _ (List.count_pos_iff.1 (Nat.pos_of_ne_zero mm))
  generalize hq : ({ g with TableLog := 6 } : Scratch) = q
  obtain ⟨q1, q2, q3, q4⟩ : q.count = g.count ∧ q.norm = g.norm ∧ q.maxCount = g.maxCount ∧ q.symbolLen = g.symbolLen := by rw [← hq]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4⟩ := fi
  obtain ⟨g1, g2, g3⟩ := hh
  have sl : q.symbolLen.toNat = m.toNat + 1 := by rw [q4]; exact f4
  have mc : q.maxCount.toInt = (most.toNat : Int) := by rw [q3, f3]; exact conv32_i most
  refine ⟨by rw [q2, f2, g3]; omega, by rw [q1, f1]; exact g1, by omega, fun v hv => ?_, fun j hj => ?_, ?_, ?_, fun j => ?_⟩
  · have hv := used hv
    rw [sl]; exact Nat.lt_succ_of_le (Nat.le_of_not_lt fun z => hv.2 (p2 v z hv.1))
  · rw [q1, f1, g2 j (by omega)]; exact t1 j (by omega)
  · rw [sl]; exact mm
  · exact ⟨y, by rw [mc, ← y2, t1 y y1]⟩
  · rw [mc]
    by_cases z : j ∈ nats a
    · have z' := (used z).1; have := UInt32.le_iff_toNat_le.1 (p1 j z'); rw [t1 j z'] at this; exact Int.ofNat_le.2 this
    · have := List.count_eq_zero.2 z; unfold nats at this; rw [this]; omega
/-- What is left when the weights are put back: they are as before. -/
theorem back {x : Option Scratch} (u : restored { d with fse := x } e a) (s : starts d.huffWeight a) : e.huffWeight.data.size = d.huffWeight.data.size ∧ (∀ k : Nat, e.huffWeight.data[k]! = d.huffWeight.data[k]!) ∧ e.fse = x ∧ others d e := by
  obtain ⟨a, b, c, r⟩ := u
  refine ⟨a, fun k => ?_, c, r⟩
  rw [b]; split
  · exact s k t!
  · rfl
theorem back_able {x : Option Scratch} (u : restored { d with fse := x } e a) (s : starts d.huffWeight a) (h : able d) (hx : ¬ x = none) (h1 : ((x.getD default).count.data.size : Int) = 256) (h2 : ((x.getD default).norm.data.size : Int) = 256) : able e := by
  obtain ⟨a, -, c, -⟩ := back u s
  cases x with
  | none => exact absurd rfl hx
  | some f => exact ⟨a.trans h.1, f, c, by exact Int.ofNat.inj h1, by exact Int.ofNat.inj h2⟩
theorem back_weighed {x : Option Scratch} (o : weighed c l d.huffWeight i) (u : restored { d with fse := x } e a) (s : starts d.huffWeight a) : weighed c l e.huffWeight i := fun k hk => by rw [(back u s).2.1]; exact o k hk
theorem others.trans (h : others r d) (g : others d e) : others r e := by
  obtain ⟨a, b, c, d, e, f⟩ := h; obtain ⟨a', b', c', d', e', f'⟩ := g
  exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e, f'.trans f⟩
theorem back_others {x : Option Scratch} (o : others r d) (u : restored { d with fse := x } e a) (s : starts d.huffWeight a) : others r e := o.trans (back u s).2.2.2
theorem able_set (h : able d) (hs : w.data.size = d.huffWeight.data.size) : able { d with huffWeight := w } := ⟨hs.trans h.1, h.2⟩
/-! ### The bytes -/
theorem lens_of (h : fits c l n) (o : weighed c l w i) (hi : i.toNat = n.toNat - 1) (sz : 256 ≤ w.data.size) :
    ((c.data.toList.map (·.nBits.toNat)).take n.toNat).dropLast.map (weight l.toNat) = (nats w).take i.toNat := by
  obtain ⟨_, _, n1, n2, n3, _⟩ := h.nums
  apply List.ext_getElem
  · simp; omega
  intro k h1 h2
  have h2 : k < i.toNat ∧ k < w.data.size := by simpa [Nat.lt_min] using h2
  have := o k h2.1
  rw [getElem!_pos w.data k h2.2, getElem!_pos c.data k (by omega)] at this
  simp [this]
theorem append_nats (hs : out.data.size = a.data.size + b.data.size) (e : ∀ k : Nat, out.data[k]! = if k < a.data.size then a.data[k]! else b.data[k - a.data.size]!) : nats out = nats a ++ nats b := by
  apply List.ext_getElem
  · simp [hs]
  intro k h1 h2
  have h1 : k < out.data.size := by simpa using h1
  have := e k
  rw [getElem!_pos out.data k h1] at this
  simp only [List.getElem_append, List.getElem_map, List.length_map, Array.length_toList, Array.getElem_toList, this]
  split
  · rename_i x; rw [getElem!_pos a.data k x]
  · rename_i x; rw [getElem!_pos b.data _ (by omega)]
theorem headed_fse {x : Option Err} (h : fits c l n) (s : starts d.huffWeight a) (o : weighed c l d.huffWeight i) (en : ¬ i < top(n)) (le : (i.toNat : Int) ≤ (top(n).toNat : Int)) (bl : able d) (ha : (a.data.size : Int) = (top(n).toNat : Int))
    (t : (x.isNone && decide (b.len < (conv (n >>> 1) : Int64))) = true) (wr : x = none → written a b) (h1 : op.data.size = dst.data.size + 1) (e1 : ∀ k : Nat, op.data[k]! = if k = dst.data.size then (conv b.len : UInt8) else dst.data[k]!)
    (h2 : out.data.size = op.data.size + b.data.size) (e2 : ∀ k : Nat, out.data[k]! = if k < op.data.size then op.data[k]! else b.data[k - op.data.size]!) : headed c l n dst out := by
  have hi := at_top h en le
  have sz := bl.1
  obtain ⟨_, _, n1, n2, _, tn⟩ := h.nums
  rw [Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨t1, t2⟩ := t
  have t1 : x = none := by cases x with | none => rfl | some e => cases t1
  rw [Int64.lt_iff_toInt_lt, len_int, conv16_i, UInt16.toNat_shiftRight] at t2
  have t2 : (b.data.size : Int) < ((n.toNat >>> 1 : Nat) : Int) := t2
  rw [Nat.shiftRight_eq_div_pow] at t2
  have wr := wr t1 (by omega)
  refine ⟨b.data.size :: nats b, ?_, ?_⟩
  · show nats out = nats dst ++ _
    rw [append_nats h2 e2, push_nats h1 e1, convi_8 (by rw [len_int]; omega) (by rw [len_int]; omega), len_int]; simp
  · rw [lens_of h o hi (by omega), ← front_nats s (by omega) (by omega)]; exact wr
theorem too_many (h : fits c l n) (x : 128 < top(n)) : 129 < (n.toNat : Int) := by
  have := h.nums; rw [UInt8.lt_iff_toNat_lt] at x; have x : 128 < top(n).toNat := x; omega
theorem first_byte {y : UInt8} (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 128) : (128 ||| (y - 1)).toNat = 127 + y.toNat := by
  have : (y - 1).toNat = y.toNat - 1 := UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 h1)
  rw [UInt8.toNat_or, this, show (128 : UInt8).toNat = 2 ^ 7 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
theorem two_weights {x y : UInt8} (hx : x.toNat ≤ 11) (hy : y.toNat ≤ 11) : (x <<< 4 ||| y).toNat = 16 * x.toNat + y.toNat := by
  have : (x <<< 4).toNat = 2 ^ 4 * x.toNat := by rw [UInt8.toNat_shiftLeft]; show x.toNat <<< 4 % 256 = _; rw [Nat.shiftLeft_eq]; omega
  rw [UInt8.toNat_or, this, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
theorem pairs_step : ∀ (j : Nat) (ws : List Nat), 2 * j < ws.length → pairs (ws.take (2 * j + 2)) = pairs (ws.take (2 * j)) ++ [16 * ws.getD (2 * j) 0 + ws.getD (2 * j + 1) 0]
  | 0, [a], _ => rfl
  | 0, a :: b :: ws, _ => by simp [pairs]
  | j + 1, [a], h => by simp at h
  | j + 1, a :: b :: ws, h => by
    have := pairs_step j ws (by simp at h; omega)
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    simp only [List.take_succ_cons, pairs, this, List.cons_append]
    simp
section
variable (h : fits c l n) (o : weighed c l w i) (en : ¬ i < top(n)) (le : (i.toNat : Int) ≤ (top(n).toNat : Int)) (sz : (w.data.size : Int) = 256) (small : ¬ 128 < top(n))
  (hw : w'.data.size = w.data.size) (ew : ∀ k : Nat, w'.data[k]! = if k = (conv top(n) : Int64).toInt.toNat then 0 else w.data[k]!)
include h small
theorem packed_start (h1 : op.data.size = dst.data.size + 1) (e1 : ∀ k : Nat, op.data[k]! = if k = dst.data.size then 128 ||| (top(n) - 1) else dst.data[k]!) : packed dst op w' top(n) 0 := by
  obtain ⟨_, _, n1, n2, _, tn⟩ := h.nums
  rw [UInt8.lt_iff_toNat_lt] at small; have small : ¬ 128 < top(n).toNat := small
  show nats op = nats dst ++ _ :: _
  rw [push_nats h1 e1, first_byte (by omega) (by omega)]; rfl
include o en le sz hw ew
omit o sz small in
theorem same_front : (nats w').take top(n).toNat = (nats w).take i.toNat := by
  have hi := at_top h en le
  obtain ⟨_, _, n1, n2, _, tn⟩ := h.nums
  rw [show i.toNat = top(n).toNat by omega]
  exact take_same hw fun k hk => by rw [ew, at8, ite_eq_right (by omega)]
theorem packed_next {x : UInt16} {op' : Slice UInt8} (p : packed dst op w' top(n) x) (ev : ((x.toNat : Int)).tmod 2 = 0) (lt : x < (conv top(n) : UInt16)) (h1 : op'.data.size = op.data.size + 1)
    (e1 : ∀ k : Nat, op'.data[k]! = if k = op.data.size then w'.data[(conv x : Int64).toInt.toNat]! <<< 4 ||| w'.data[(conv (x + 1) : Int64).toInt.toNat]! else op.data[k]!) : packed dst op' w' top(n) (x + 2) := by
  have hi := at_top h en le
  have sf := same_front h en le hw ew
  obtain ⟨_, _, n1, n2, _, tn⟩ := h.nums
  rw [even] at ev
  rw [UInt16.lt_iff_toNat_lt, conv8_16] at lt
  have x1 : (x + 1).toNat = x.toNat + 1 := by rw [UInt16.toNat_add]; show (_ + 1) % 65536 = _; omega
  have x2 : (x + 2).toNat = x.toNat + 2 := by rw [UInt16.toNat_add]; show (_ + 2) % 65536 = _; omega
  rw [conv16_i, conv16_i, x1] at e1
  have sm := small_weights h o
  rw [← sf] at sm
  have len : ((nats w').take top(n).toNat).length = top(n).toNat := by simp; omega
  have get (k : Nat) (hk : k ≤ top(n).toNat) : (w'.data[k]!).toNat = ((nats w').take top(n).toNat).getD k 0 := by
    by_cases y : k = top(n).toNat
    · rw [ew, at8, ite_eq_left y, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, nats_get (by omega)]
  have le11 (k : Nat) (hk : k ≤ top(n).toNat) : (w'.data[k]!).toNat ≤ 11 := by
    rw [get k hk]
    by_cases y : k < top(n).toNat
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact sm _ (List.getElem_mem _)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have st := pairs_step (x.toNat / 2) ((nats w').take top(n).toNat) (by omega)
  rw [show 2 * (x.toNat / 2) = x.toNat by omega] at st
  have p : nats op = nats dst ++ (127 + top(n).toNat) :: pairs (((nats w').take top(n).toNat).take x.toNat) := p
  show nats op' = nats dst ++ (127 + top(n).toNat) :: pairs (((nats w').take top(n).toNat).take (x + 2).toNat)
  have two := two_weights (le11 x.toNat (by omega)) (le11 (x.toNat + 1) (by omega))
  rw [push_nats h1 e1, x2, st, p]
  simp only [Int.toNat_natCast] at two ⊢
  rw [two, get _ (by omega), get _ (by omega)]; simp
theorem headed_raw {x : UInt16} (p : packed dst op w' top(n) x) (lt : ¬ x < (conv top(n) : UInt16)) : headed c l n dst op := by
  have hi := at_top h en le
  have sf := same_front h en le hw ew
  obtain ⟨_, _, n1, n2, _, tn⟩ := h.nums
  rw [UInt16.lt_iff_toNat_lt, conv8_16] at lt
  rw [UInt8.lt_iff_toNat_lt] at small; have small : ¬ 128 < top(n).toNat := small
  have sm := small_weights h o
  have len : ((nats w).take i.toNat).length = top(n).toNat := by simp; omega
  have p : nats op = nats dst ++ (127 + top(n).toNat) :: pairs (((nats w').take top(n).toNat).take x.toNat) := p
  rw [sf, List.take_of_length_le (by omega)] at p
  refine ⟨_, p, ?_⟩
  rw [lens_of h o hi (by omega)]
  have := Header.direct (ws := (nats w).take i.toNat) (by omega) (by omega) sm
  rw [len] at this; exact this
end
end fencgo
