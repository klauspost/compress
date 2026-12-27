import fencgo.fencgo_gen
import fencgo.lemmasc
import encgo.lemmasd
import Bridge.WrittenStream
/-! fse's `buildCTable` is zstd's: what it knows of a `Scratch`, zstd's proof knows of an `fseEncoder` with the same fields. -/
open Go2Lean Bridge
namespace fencgo
/-- The fields that both have. Of the entries, only how many there are: they have another type. -/
def enc (s : Scratch) : encgo.fseEncoder :=
  { symbolLen := s.symbolLen, actualTableLog := s.actualTableLog, norm := s.norm,
    ct := { tableSymbol := s.ct.tableSymbol, stateTable := s.ct.stateTable, symbolTT := ⟨s.ct.symbolTT.data.map fun _ => default, by simpa using s.ct.symbolTT.size_lt⟩ } }
variable {s e : Scratch} {i : Int64} {h p : UInt32} {r : Int16} {a : Slice Int16}
theorem valid_e : valid s = encgo.valid (enc s) := rfl
theorem same_e : same s e = encgo.same (enc s) (enc e) := rfl
theorem sums_e : sums s a i = encgo.sums (enc s) a i := rfl
theorem lows_e : lows s i h = encgo.lows (enc s) i h := rfl
theorem going_e : going s i r h p = encgo.going (enc s) i r h p := rfl
theorem gone_e : gone1 s i r h p = encgo.gone (enc s) i r h p := rfl
theorem free_e : free s i r p = encgo.free (enc s) i r p := rfl
theorem rest_e : rest s p = encgo.rest (enc s) p := rfl
theorem spread_e : spread s = encgo.spread (enc s) := rfl
theorem placed_e : placed s a i = encgo.placed (enc s) a i := rfl
theorem filed_e : filed s = encgo.filed (enc s) := rfl
theorem begins_e {n : Slice Int16} : begins n a = encgo.begins n a := rfl
theorem logOf_e : logOf h p = encgo.logOf h p := rfl
theorem steps_e : steps h p = encgo.steps h p := rfl
theorem norm_e : s.norm = (enc s).norm := rfl
theorem len_e : s.symbolLen = (enc s).symbolLen := rfl
theorem log_e : s.actualTableLog = (enc s).actualTableLog := rfl
/-! A shift is rewritten as a whole: `simp` would leave the old number in what decides the `if`. -/
theorem shl_e {x : UInt32} : (if s.actualTableLog.toNat < 32 then x <<< UInt32.ofNat s.actualTableLog.toNat else 0) = if (enc s).actualTableLog.toNat < 32 then x <<< UInt32.ofNat (enc s).actualTableLog.toNat else 0 := rfl
theorem shl_sub_e {x y : UInt32} : (if ((conv s.actualTableLog : UInt32) - y).toNat < 32 then x <<< UInt32.ofNat ((conv s.actualTableLog : UInt32) - y).toNat else 0) =
    if ((conv (enc s).actualTableLog : UInt32) - y).toNat < 32 then x <<< UInt32.ofNat ((conv (enc s).actualTableLog : UInt32) - y).toNat else 0 := rfl
theorem sym_e : s.ct.tableSymbol = (enc s).ct.tableSymbol := rfl
theorem st_e : s.ct.stateTable = (enc s).ct.stateTable := rfl
theorem put_sym {t : Slice UInt8} : enc { s with ct := { s.ct with tableSymbol := t } } = { enc s with ct := { (enc s).ct with tableSymbol := t } } := rfl
theorem put_st {t : Slice UInt16} : enc { s with ct := { s.ct with stateTable := t } } = { enc s with ct := { (enc s).ct with stateTable := t } } := rfl
theorem put_zero {b : Bool} : enc { s with zeroBits := b } = enc s := rfl
theorem sized_of {a : Slice UInt8} {b : Slice UInt16} {c : Slice symbolTransform} (h : (s.actualTableLog.toNat : Int) ≤ 9)
    (ha : (a.data.size : Int) = (if s.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat s.actualTableLog.toNat else 0).toInt)
    (hb : (b.data.size : Int) = (if s.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat s.actualTableLog.toNat else 0).toInt) (hc : (c.data.size : Int) = Int64.toInt 256) :
    sized { s with ct := { tableSymbol := a, stateTable := b, symbolTT := c } } := by
  rw [shift_int h] at ha hb
  exact ⟨Int.ofNat.inj ha, Int.ofNat.inj hb, Int.ofNat.inj hc⟩
theorem tt_size : (enc s).ct.symbolTT.data.size = s.ct.symbolTT.data.size := Array.size_map ..
theorem sized_e : sized s = encgo.sized (enc s) := propext ⟨fun h => ⟨h.1, h.2.1, tt_size.trans h.2.2⟩, fun h => ⟨h.1, h.2.1, tt_size.symm.trans h.2.2⟩⟩
theorem same_tt {t : Slice symbolTransform} (h : encgo.same (enc s) (enc e)) : encgo.same (enc s) (enc { e with ct := { e.ct with symbolTT := t } }) := h
theorem filed_tt {t : Slice symbolTransform} (h : encgo.filed (enc s)) : encgo.filed (enc { s with ct := { s.ct with symbolTT := t } }) := h
theorem sized_tt {t : Slice symbolTransform} (h : encgo.sized (enc s)) (l : t.data.size = s.ct.symbolTT.data.size) : encgo.sized (enc { s with ct := { s.ct with symbolTT := t } }) := by
  rw [← sized_e] at h ⊢; exact ⟨h.1, h.2.1, l.trans h.2.2⟩
theorem sized.at (h : encgo.sized (enc s)) : (enc s).ct.tableSymbol.data.size = 2 ^ (enc s).actualTableLog.toNat ∧ (enc s).ct.stateTable.data.size = 2 ^ (enc s).actualTableLog.toNat ∧ s.ct.symbolTT.data.size = 256 := by rw [← sized_e] at h; exact h

/-! ### What differs: the entries, which have 32 bits in fse -/
open Zstd.Fse
abbrev elg (s : Scratch) : Nat := (enc s).actualTableLog.toNat
abbrev probs (s : Scratch) : List Int := encgo.pr (enc s)
theorem entries.at {n : Int16} (g : entries s i n) : n.toInt = (first (probs s) i.toInt.toNat : Nat) ∧
    Zstd.Enc.Entries (elg s) (probs s) i.toInt.toNat (s.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)) (s.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)) := g
theorem entries_start : entries s 0 0 := ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
variable {d0 d v w : Scratch} {xs : Slice Int16} {n : Int16}
theorem skip_of (x : xs.data[i.toInt.toNat]! = 0) (hv : encgo.valid (enc d0)) (b : encgo.begins (enc d).norm xs) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v))
    (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g : entries v i n) : entries v (i + 1) n := by
  have w' := encgo.valid_same hv q'
  have k := w'.nums; have m := q.nums.1; have m' := q'.nums.1; have k6 : (probs v).length = _ := k.2.2.2.2.2
  obtain ⟨i1, i2⟩ := encgo.idx h0 hi (Nat.le_refl _)
  have y := encgo.head_val (v := enc v) hv b ls (Nat.le_refl _) q q' i1
  exact encgo.entries_pass (L := elg v) (c := probs v) g.at.1 g.at.2 (by omega) (by rw [next_int h0 (by omega)]; omega) (by rw [← y, x]; rfl)
theorem going_start (hv : encgo.valid (enc d0)) (q : encgo.same (enc d0) (enc v)) (g : encgo.lows (enc v) (conv (enc v).symbolLen) h) : encgo.going (enc v) 0 0 h 0 := encgo.going_start (encgo.valid_same hv q) g
theorem free_start : encgo.free (enc v) 0 0 0 := encgo.free_start (d := enc v)
theorem placed_begin {a a' : Slice Int16} {x : Int16} (e : ∀ k : Nat, a'.data[k]! = if k = (conv d.symbolLen : Int64).toInt.toNat then x else a.data[k]!) (hv : encgo.valid (enc d0)) (g : encgo.sums (enc d) a (conv (enc d).symbolLen))
    (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v)) (hs : a'.data.size = a.data.size) : encgo.placed (enc v) a' 0 := encgo.placed_begin (d := enc d) e hv g q q' hs
theorem spread_of (g : encgo.going (enc v) i 0 h p) (f : encgo.free (enc v) i 0 p) (h2 : ¬ i < xs.len) (hv : encgo.valid (enc d0)) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v))
    (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) : encgo.spread (enc v) := (encgo.table_of (d := enc d) g f h2 hv ls q q' h0 h1).2
theorem placed_next {a a' : Slice Int16} {t : Slice UInt16}
    (e : ∀ k : Nat, t.data[k]! = if k = (conv (a.data[(conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat]!) : Int64).toInt.toNat then
      (conv ((conv (if d0.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat d0.actualTableLog.toNat else 0) : Int64) + i) : UInt16) else v.ct.stateTable.data[k]!)
    (e' : ∀ k : Nat, a'.data[k]! = if k = (conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat then a.data[(conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat]! + 1 else a.data[k]!)
    (hv : encgo.valid (enc d0)) (g : encgo.placed (enc v) a i) (sp : encgo.spread (enc d)) (z : encgo.sized (enc d)) (z' : encgo.sized (enc v)) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v)) (hi : i < d.ct.tableSymbol.len) (h0 : 0 ≤ i.toInt)
    (ht : t.data.size = v.ct.stateTable.data.size) (ha : a'.data.size = a.data.size) : encgo.placed (enc { v with ct := { v.ct with stateTable := t } }) a' (i + 1) :=
  encgo.placed_next (d := enc d) (v := enc v) hv g sp z z' q q' hi h0 ht e ha e'
theorem tt_lt (hi : i < xs.len) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat) (q : encgo.same (enc d0) (enc d)) (hv : encgo.valid (enc d0)) (sz : encgo.sized (enc v)) : i.toInt < v.ct.symbolTT.data.size := by
  have k := (encgo.valid_same hv q).nums.2.2.1; have s2 := (sized.at sz).2.2
  rw [Int64.lt_iff_toInt_lt, len_int] at hi; omega
theorem tt_lt' {t : Slice symbolTransform} (ht : t.data.size = v.ct.symbolTT.data.size) (hi : i < xs.len) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat) (q : encgo.same (enc d0) (enc d)) (hv : encgo.valid (enc d0)) (sz : encgo.sized (enc v)) :
    i.toInt < t.data.size := by rw [ht]; exact tt_lt hi ls q hv sz
/-- `v` with these entries has those of the first `i` symbols. -/
def made (v : Scratch) (u : Slice symbolTransform) (i : Int64) (n : Int16) : Prop := entries { v with ct := { v.ct with symbolTT := u } } i n
theorem made_e {u : Slice symbolTransform} : entries { v with ct := { v.ct with symbolTT := u } } i n = made v u i n := rfl
/-- The entries are what they are in zstd, but for their type. -/
theorem entry_of {t u : Slice symbolTransform} {n' a : Int16} {z : UInt32} (hv : encgo.valid (enc d0)) (b : encgo.begins (enc d).norm xs) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v))
    (sz : encgo.sized (enc v)) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g : entries v i n) (h1 : t.data.size = v.ct.symbolTT.data.size) (h2 : u.data.size = t.data.size) {f0 : Int32}
    (e1 : ∀ k : Nat, t.data[k]! = if k = i.toInt.toNat then { deltaFindState := f0, deltaNbBits := z } else v.ct.symbolTT.data[k]!)
    (e2 : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { deltaFindState := conv a, deltaNbBits := (t.data[i.toInt.toNat]!).deltaNbBits } else t.data[k]!)
    (o : n'.toInt = n.toInt + cells (xs.data[i.toInt.toNat]!).toInt ∧ Zstd.Enc.Entry (elg v) (cells (xs.data[i.toInt.toNat]!).toInt) (first (probs v) i.toInt.toNat) z.toNat a.toInt) :
    made v u (i + 1) n' := by
  have w' := encgo.valid_same hv q'
  have k := w'.nums; have m := q.nums.1; have m' := q'.nums.1; have s2 := (sized.at sz).2.2; have k6 : (probs v).length = _ := k.2.2.2.2.2
  obtain ⟨i1, i2⟩ := encgo.idx h0 hi (Nat.le_refl _)
  obtain ⟨u1, u2⟩ := encgo.two_writes (k := i.toInt.toNat) (by omega) h1 e1 h2 e2
  have tb := e1 i.toInt.toNat
  rw [ite_eq_left rfl] at tb
  refine encgo.entries_next (L := elg v) (c := probs v) (t := v.ct.symbolTT) (t' := u) (nb := fun x : symbolTransform => x.deltaNbBits.toNat) (fs := fun x : symbolTransform => x.deltaFindState.toInt)
    g.at.1 g.at.2 (by omega) (by omega) (by rw [next_int h0 (by omega)]; omega) (encgo.head_val hv b ls (Nat.le_refl _) q q' i1) u1 u2 o.1 ?_
  dsimp only
  rw [tb, show (conv a : Int32).toInt = a.toInt from conv16i_32i a]
  exact o.2
theorem one_of {t u : Slice symbolTransform} {f0 : Int32} (x : xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1)
    (e2 : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { deltaFindState := conv (n - 1), deltaNbBits := (t.data[i.toInt.toNat]!).deltaNbBits } else t.data[k]!)
    (e1 : ∀ k : Nat, t.data[k]! = if k = i.toInt.toNat then { deltaFindState := f0, deltaNbBits := (conv (enc w).actualTableLog : UInt32) <<< 16 - (if (enc w).actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat (enc w).actualTableLog.toNat else 0) } else v.ct.symbolTT.data[k]!)
    (b : encgo.begins (enc d).norm xs) (hv : encgo.valid (enc d0)) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v)) (qw : encgo.same (enc d0) (enc w)) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat)
    (sz : encgo.sized (enc v)) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g : entries v i n) (h1 : t.data.size = v.ct.symbolTT.data.size) (h2 : u.data.size = t.data.size) : made v u (i + 1) (n + 1) :=
  entry_of hv b ls q q' sz h0 hi g h1 h2 e1 e2 (encgo.one_entry x b hv qw ls q q' h0 hi g.at.1)
theorem more_of {t u : Slice symbolTransform} {f0 : Int32} {hb : UInt32} (x : ¬ (xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1)) (x0 : ¬ xs.data[i.toInt.toNat]! = 0) (elg : encgo.logOf (conv (xs.data[i.toInt.toNat]! - 1)) hb)
    (e2 : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { deltaFindState := conv (n - xs.data[i.toInt.toNat]!), deltaNbBits := (t.data[i.toInt.toNat]!).deltaNbBits } else t.data[k]!)
    (e1 : ∀ k : Nat, t.data[k]! = if k = i.toInt.toNat then { deltaFindState := f0, deltaNbBits := ((conv (enc w).actualTableLog : UInt32) - hb) <<< 16 - (if ((conv (enc w).actualTableLog : UInt32) - hb).toNat < 32 then (conv (xs.data[i.toInt.toNat]!) : UInt32) <<< UInt32.ofNat ((conv (enc w).actualTableLog : UInt32) - hb).toNat else 0) } else v.ct.symbolTT.data[k]!)
    (b : encgo.begins (enc d).norm xs) (hv : encgo.valid (enc d0)) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v)) (qw : encgo.same (enc d0) (enc w)) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat)
    (sz : encgo.sized (enc v)) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g : entries v i n) (h1 : t.data.size = v.ct.symbolTT.data.size) (h2 : u.data.size = t.data.size) : made v u (i + 1) (n + xs.data[i.toInt.toNat]!) :=
  entry_of hv b ls q q' sz h0 hi g h1 h2 e1 e2 (encgo.more_entry x x0 elg b hv qw ls q q' h0 hi g.at.1)
theorem total_of (g : entries v i n) (h2 : ¬ i < xs.len) (hv : encgo.valid (enc d0)) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v)) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) :
    n = (conv (if (enc d0).actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat (enc d0).actualTableLog.toNat else 0) : Int16) := by
  have w' := encgo.valid_same hv q'
  have a : n.toInt = 2 ^ elg v := by
    rw [g.at.1, encgo.all_of hv ls q q' h0 h1 h2, ← w'.nums.2.2.2.2.2, Valid.first_all (show Valid (elg v) (probs v) from w'.2.2)]; simp
  have p := encgo.pow_le w'
  have t := encgo.ts_nat hv q'
  change n = (conv (encgo.ts (enc d0)) : Int16)
  apply int16_eq.2
  rw [a, conv32_16i (by omega), t]; simp [elg]
/-- With two symbols, none has all cells. -/
theorem few_of {L k : Nat} {c : List Int} (v : Valid L c) (t : ∃ i j, i ≠ j ∧ c.getD i 0 ≠ 0 ∧ c.getD j 0 ≠ 0) (hk : k < c.length) : cells (c.getD k 0) < 2 ^ L := by
  obtain ⟨j, n, hj⟩ : ∃ j, j ≠ k ∧ c.getD j 0 ≠ 0 := by
    obtain ⟨i, j, ne, h1, h2⟩ := t
    by_cases e : i = k
    · exact ⟨j, fun x => ne (e.trans x.symm), h2⟩
    · exact ⟨i, e, h1⟩
  have l : j < c.length := by
    refine Nat.lt_of_not_le fun h => hj ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
  have g := v.ge j
  have p : 1 ≤ cells (c.getD j 0) := by unfold cells; split <;> omega
  have f1 := v.first_fit hk; have f2 := v.first_fit l
  rcases Nat.lt_or_gt_of_ne n with h | h
  · have := first_le h (Nat.le_of_lt hk); omega
  · have := first_le h (Nat.le_of_lt l); omega
theorem ready_of (g : entries v i n) (h2 : ¬ i < xs.len) (f : encgo.filed (enc v)) (t : two d0) (hv : encgo.valid (enc d0)) (ls : (xs.data.size : Int) = (enc d).symbolLen.toNat) (q : encgo.same (enc d0) (enc d)) (q' : encgo.same (enc d0) (enc v)) (sz : encgo.sized (enc v))
    (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) : ready v := by
  have w' := encgo.valid_same hv q'
  have vv : Valid (elg v) (probs v) := w'.2.2
  have k6 : (probs v).length = _ := w'.nums.2.2.2.2.2
  have en := g.at.2
  rw [encgo.all_of hv ls q q' h0 h1 h2, ← k6] at en
  have t : ∃ i j, i ≠ j ∧ (probs v).getD i 0 ≠ 0 ∧ (probs v).getD j 0 ≠ 0 := by
    have e : probs v = probs d0 := by obtain ⟨a, b, c⟩ := q'; show encgo.pr _ = encgo.pr _; unfold encgo.pr; rw [a, c]
    rw [e]; exact t
  exact ⟨vv, (sized.at sz).2.1, (sized.at sz).2.2, Zstd.Enc.for_of vv f en, fun k hk h0 => by
    have b := (Zstd.Enc.start_of (T := tab v) vv f en hk h0).2.2.2.2.2.2.2
    have h0 : (probs v).getD k 0 ≠ 0 := h0
    have g := vv.ge k
    have := (Nat.log2_lt (k := elg v) (show cells ((probs v).getD k 0) ≠ 0 by unfold cells; split <;> omega)).2 (few_of vv t hk)
    exact Nat.lt_of_lt_of_eq (by omega) b.symm⟩
/-- What `mid_low` and `mid_other` say, for what `vcgen` says where the two ways meet. -/
theorem mid_of {a a' : Slice Int16} {h' : UInt32} (hv : encgo.valid (enc d0))
    (o : (d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! = -1 ∧ ∃ (_ : Int16) (b : Slice Int16), (b.data.size = a.data.size ∧ ∀ k : Nat, b.data[k]! = if k = (conv (d.symbolLen - 1) + 1 : Int64).toInt.toNat then
        a.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! + 1 else a.data[k]!) ∧ ∃ w, d = w ∧ ∃ t : Slice UInt8, (t.data.size = w.ct.tableSymbol.data.size ∧ ∀ k : Nat, t.data[k]! = if k = (conv h : Int64).toInt.toNat then
        (conv (conv (d.symbolLen - 1) : Int64) : UInt8) else w.ct.tableSymbol.data[k]!) ∧ v = { w with ct := { w.ct with tableSymbol := t } } ∧ h' = h - 1 ∧ a' = b) ∨
      ¬ d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! = -1 ∧ ∃ (_ : Int16) (b : Slice Int16), (b.data.size = a.data.size ∧ ∀ k : Nat, b.data[k]! = if k = (conv (d.symbolLen - 1) + 1 : Int64).toInt.toNat then
        a.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! + d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! else a.data[k]!) ∧ v = d ∧ h' = h ∧ a' = b)
    (q' : encgo.same (enc d0) (enc d)) (z : encgo.sized (enc d)) (g : encgo.sums (enc d) a i) (l : encgo.lows (enc d) i h) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) (h2 : ¬ i < xs.len) {e : Scratch} (ls : (xs.data.size : Int) = (e.symbolLen - 1).toNat)
    (q : encgo.same (enc d0) (enc e)) :
    v.Out = d.Out ∧ (v.count = d.count ∧ v.br = d.br) ∧ encgo.same (enc d0) (enc v) ∧ encgo.sized (enc v) ∧ encgo.sums (enc v) a' (conv (enc v).symbolLen) ∧ encgo.lows (enc v) (conv (enc v).symbolLen) h' := by
  rcases o with ⟨x, _, b, ⟨hb, eb⟩, _, rfl, t, ⟨ht, et⟩, rfl, rfl, rfl⟩ | ⟨x, _, b, ⟨hb, eb⟩, rfl, rfl, rfl⟩
  · exact ⟨rfl, ⟨rfl, rfl⟩, q', encgo.mid_low hv q' z g l h0 h1 h2 ls q x hb eb ht et⟩
  · exact ⟨rfl, ⟨rfl, rfl⟩, q', z, encgo.mid_other hv q' z g l h0 h1 h2 ls q x hb eb⟩
theorem kept_trans {a b c : Scratch} (h : a.count = b.count ∧ a.br = b.br) (k : b.count = c.count ∧ b.br = c.br) : a.count = c.count ∧ a.br = c.br := ⟨h.1.trans k.1, h.2.trans k.2⟩
/-- What the loop over the cells starts with, where `zeroBits` may have changed. -/
theorem zero_of {d0 : Scratch} {s x : Option Scratch} {b : Prop} {i : Int64} {h p : UInt32} (o : (b ∧ ∃ v, s = some v ∧ x = some { v with zeroBits := true }) ∨ ¬ b ∧ x = s) (n : ¬ s = none) (q : encgo.same (enc d0) (enc (s.getD default)))
    (z : encgo.sized (enc (s.getD default))) (u : (s.getD default).Out = d0.Out) (c : (s.getD default).count = d0.count ∧ (s.getD default).br = d0.br) (g : encgo.going (enc (s.getD default)) i 0 h p) (f : encgo.free (enc (s.getD default)) i 0 p) :
    ¬ x = none ∧ encgo.same (enc d0) (enc (x.getD default)) ∧ encgo.sized (enc (x.getD default)) ∧ (x.getD default).Out = d0.Out ∧ encgo.going (enc (x.getD default)) i 0 h p ∧ encgo.free (enc (x.getD default)) i 0 p ∧ (x.getD default).count = d0.count ∧ (x.getD default).br = d0.br := by
  rcases o with ⟨-, v, rfl, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨by simp, q, z, u, g, f, c⟩
  · exact ⟨n, q, z, u, g, f, c⟩
end fencgo
