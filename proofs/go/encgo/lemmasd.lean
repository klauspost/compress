import encgo.lemmasc
/-! What `vcgen` asks of `buildCTable`, from the lemmas about its loops. -/
open Go2Lean Std.WP Bridge
set_option linter.unusedVariables false
namespace encgo
open Zstd.Fse
/-- Go's `tableSize`. -/
abbrev ts (d : fseEncoder) : UInt32 := if d.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat d.actualTableLog.toNat else 0
variable {d0 d v : fseEncoder} {xs a a' : Slice Int16} {i : Int64} {h h' p : UInt32}
theorem ts_nat (hv : valid d0) (q : same d0 v) : (ts d0).toNat = 2 ^ v.actualTableLog.toNat := by rw [q.2.1]; exact size_nat hv
/-- A probability that `head` gives. -/
theorem head_val {n : UInt16} {k : Nat} (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = n.toNat) (hn : n.toNat ≤ d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (hk : k < xs.data.size) :
    (xs.data[k]!).toInt = (pr v).getD k 0 := head_get (valid_same hv q) (same_of q q') b ls hn (by omega)
theorem idx {n : Nat} (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (hn : xs.data.size ≤ n) : i.toInt.toNat < xs.data.size ∧ i.toInt < n := by
  rw [Int64.lt_iff_toInt_lt, len_int] at hi; omega
theorem pred_le (hv : valid d0) (q : same d0 d) : (d.symbolLen - 1).toNat = d.symbolLen.toNat - 1 := pred16 (valid_same hv q).nums.2.1
theorem idx8 (h0 : 0 ≤ i.toInt) (h : i.toInt < 255) : (conv (conv i : UInt8) : Int64).toInt.toNat = i.toInt.toNat ∧ (conv ((conv i : UInt8) + 1) : Int64).toInt.toNat = i.toInt.toNat + 1 := by
  have e := convi_8 h0 (by omega)
  rw [conv8_i, conv8_i, UInt8.toNat_add, e, show (1 : UInt8).toNat = 1 from rfl]; omega

/-! ### Numbers that Go goes on to -/
theorem ts_le (hv : valid d) : ((ts d).toNat : Int) ≤ 512 := by
  have := pow_le hv
  rw [size_nat hv]; omega
/-! ### The first loop -/
theorem loop_low {t : Slice UInt8} (x : xs.data[i.toInt.toNat]! = -1) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = (d.symbolLen - 1).toNat) (q : same d0 d) (q' : same d0 v) (g : sums v a i) (l : lows v i h) (h0 : 0 ≤ i.toInt)
    (hi : i < xs.len) (ha : a'.data.size = a.data.size)
    (ea : ∀ k : Nat, a'.data[k]! = if k = (conv ((conv i : UInt8) + 1) : Int64).toInt.toNat then a.data[(conv (conv i : UInt8) : Int64).toInt.toNat]! + 1 else a.data[k]!)
    (ht : t.data.size = v.ct.tableSymbol.data.size) (et : ∀ k : Nat, t.data[k]! = if k = (conv h : Int64).toInt.toNat then (conv i : UInt8) else v.ct.tableSymbol.data[k]!) :
    sums { v with ct := { v.ct with tableSymbol := t } } a' (i + 1) ∧ lows { v with ct := { v.ct with tableSymbol := t } } (i + 1) (h - 1) := by
  have w := valid_same hv q'
  have p1 := pred_le hv q; have n := q.nums.1; have n' := q'.nums.1; have k := w.nums
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := v) hv b ls (by omega) q q' i1
  rw [x] at y
  obtain ⟨j1, j2⟩ := idx8 h0 (by omega)
  have s := next_int h0 (by omega)
  exact ⟨sums_step (d := v) w ⟨rfl, rfl, rfl⟩ g (by omega) (by omega) j1 j2 ha ea (by rw [← y]; rfl), lows_low w l (by omega) (by omega) y.symm (convi_8 h0 (by omega)) ht et⟩
theorem loop_other (x : ¬ xs.data[i.toInt.toNat]! = -1) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = (d.symbolLen - 1).toNat) (q : same d0 d) (q' : same d0 v) (g : sums v a i) (l : lows v i h) (h0 : 0 ≤ i.toInt)
    (hi : i < xs.len) (ha : a'.data.size = a.data.size)
    (ea : ∀ k : Nat, a'.data[k]! = if k = (conv ((conv i : UInt8) + 1) : Int64).toInt.toNat then a.data[(conv (conv i : UInt8) : Int64).toInt.toNat]! + xs.data[i.toInt.toNat]! else a.data[k]!) :
    sums v a' (i + 1) ∧ lows v (i + 1) h := by
  have w := valid_same hv q'
  have p1 := pred_le hv q; have n := q.nums.1; have n' := q'.nums.1; have k := w.nums
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := v) hv b ls (by omega) q q' i1
  obtain ⟨j1, j2⟩ := idx8 h0 (by omega)
  have s := next_int h0 (by omega)
  have x : ¬ (pr v).getD i.toInt.toNat 0 = -1 := by rw [← y]; exact fun e => x (int16_eq.2 e)
  have ge := w.2.2.ge i.toInt.toNat
  change -1 ≤ (pr v).getD i.toInt.toNat 0 at ge
  exact ⟨sums_step (d := v) w ⟨rfl, rfl, rfl⟩ g (by omega) (by omega) j1 j2 ha ea (by rw [y, cells_other x]; omega), lows_other l (by omega) x⟩
theorem loop_high (x : xs.data[i.toInt.toNat]! = -1) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = (d.symbolLen - 1).toNat) (q : same d0 d) (q' : same d0 v) (z : sized v) (l : lows v i h) (h0 : 0 ≤ i.toInt)
    (hi : i < xs.len) : (conv h : Int64).toInt < (v.ct.tableSymbol.data.size : Int) := by
  have w := valid_same hv q'
  have p1 := pred_le hv q; have n := q.nums.1; have n' := q'.nums.1; have k := w.nums
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := v) hv b ls (by omega) q q' i1
  rw [x] at y
  have := high_of w l (by omega) y.symm; have := pow_le w
  rw [conv32_i, z.1]; omega

/-! ### The last symbol -/
/-- Where the first loop ends. -/
theorem at_end (hv : valid d0) (ls : (xs.data.size : Int) = (d.symbolLen - 1).toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) (h2 : ¬ i < xs.len) :
    i.toInt.toNat + 1 = v.symbolLen.toNat ∧ (conv (v.symbolLen - 1) : Int64).toInt.toNat = i.toInt.toNat ∧ (conv (v.symbolLen - 1) + 1 : Int64).toInt.toNat = i.toInt.toNat + 1 := by
  have w := valid_same hv q'
  have p1 := pred_le hv q; have p2 := pred_le hv q'; have n := q.nums.1; have n' := q'.nums.1; have k := w.nums
  rw [Int64.lt_iff_toInt_lt, len_int] at h2; rw [len_int] at h1
  have e : (conv (v.symbolLen - 1) : Int64).toInt = v.symbolLen.toNat - 1 := by rw [conv16_i, p2]; omega
  have e' := next_int (i := (conv (v.symbolLen - 1) : Int64)) (by omega) (by omega)
  omega
theorem last_high (hv : valid d0) (ls : (xs.data.size : Int) = (d.symbolLen - 1).toNat) (q : same d0 d) (q' : same d0 v) (z : sized v) (l : lows v i h) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len)
    (h2 : ¬ i < xs.len) (x : v.norm.data[(conv (v.symbolLen - 1) : Int64).toInt.toNat]! = -1) : (conv h : Int64).toInt < (v.ct.tableSymbol.data.size : Int) := by
  have w := valid_same hv q'
  obtain ⟨e1, e2, e3⟩ := at_end hv ls q q' h0 h1 h2
  rw [e2] at x
  have y := pr_get w (i := i.toInt.toNat) (by omega)
  have := high_of w l (by omega) (by rw [y, x]; rfl); have := pow_le w
  rw [conv32_i, z.1]; omega
/-- The last symbol, when its probability is below 1, -/
theorem mid_low {xs b : Slice Int16} {t : Slice UInt8} (hv : valid d0) (q' : same d0 d) (z : sized d) (g : sums d a i) (l : lows d i h) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) (h2 : ¬ i < xs.len) {e : fseEncoder} (ls : (xs.data.size : Int) = (e.symbolLen - 1).toNat) (q : same d0 e)
    (x : d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! = -1) (hb : b.data.size = a.data.size)
    (eb : ∀ k : Nat, b.data[k]! = if k = (conv (d.symbolLen - 1) + 1 : Int64).toInt.toNat then a.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! + 1 else a.data[k]!)
    (ht : t.data.size = d.ct.tableSymbol.data.size) (et : ∀ k : Nat, t.data[k]! = if k = (conv h : Int64).toInt.toNat then (conv (conv (d.symbolLen - 1) : Int64) : UInt8) else d.ct.tableSymbol.data[k]!) :
    sized { d with ct := { d.ct with tableSymbol := t } } ∧ sums { d with ct := { d.ct with tableSymbol := t } } b (conv d.symbolLen) ∧ lows { d with ct := { d.ct with tableSymbol := t } } (conv d.symbolLen) (h - 1) := by
  have w := valid_same hv q'
  obtain ⟨e1, e2, e3⟩ := at_end hv ls q q' h0 h1 h2
  have k := w.nums
  have y := pr_get w (i := i.toInt.toNat) (by omega)
  have j : (conv d.symbolLen : Int64).toInt.toNat = i.toInt.toNat + 1 := by rw [conv16_i]; omega
  rw [e2, e3] at eb; rw [e2] at x
  rw [x] at y
  refine ⟨sized_symbol z ht, sums_step w ⟨rfl, rfl, rfl⟩ g (by omega) j rfl rfl hb eb (by rw [y]; rfl), lows_low w l (by omega) j y ?_ ht et⟩
  rw [convi_8] <;> (rw [conv16_i, pred_le hv q']; omega)
/-- and when not. -/
theorem mid_other {xs b : Slice Int16} (hv : valid d0) (q' : same d0 d) (z : sized d) (g : sums d a i) (l : lows d i h) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) (h2 : ¬ i < xs.len) {e : fseEncoder} (ls : (xs.data.size : Int) = (e.symbolLen - 1).toNat) (q : same d0 e)
    (x : ¬ d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! = -1) (hb : b.data.size = a.data.size)
    (eb : ∀ k : Nat, b.data[k]! = if k = (conv (d.symbolLen - 1) + 1 : Int64).toInt.toNat then a.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! + d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! else a.data[k]!) :
    sums d b (conv d.symbolLen) ∧ lows d (conv d.symbolLen) h := by
  have w := valid_same hv q'
  obtain ⟨e1, e2, e3⟩ := at_end hv ls q q' h0 h1 h2
  have k := w.nums
  have y := pr_get w (i := i.toInt.toNat) (by omega)
  have j : (conv d.symbolLen : Int64).toInt.toNat = i.toInt.toNat + 1 := by rw [conv16_i]; omega
  rw [e2, e3] at eb; rw [e2] at x
  have x : ¬ (pr d).getD i.toInt.toNat 0 = -1 := by rw [y]; exact fun e => x (int16_eq.2 e)
  have ge := w.2.2.ge i.toInt.toNat
  change -1 ≤ (pr d).getD i.toInt.toNat 0 at ge
  exact ⟨sums_step w ⟨rfl, rfl, rfl⟩ g (by omega) j rfl rfl hb eb (by rw [← y, cells_other x]; omega), lows_other l j x⟩
theorem mid_of {xs : Slice Int16} (hv : valid d0)
    (o : (d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! = -1 ∧ ∃ (_ : Int16) (b : Slice Int16), (b.data.size = a.data.size ∧ ∀ k : Nat, b.data[k]! = if k = (conv (d.symbolLen - 1) + 1 : Int64).toInt.toNat then
        a.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! + 1 else a.data[k]!) ∧ ∃ w, d = w ∧ ∃ t : Slice UInt8, (t.data.size = w.ct.tableSymbol.data.size ∧ ∀ k : Nat, t.data[k]! = if k = (conv h : Int64).toInt.toNat then
        (conv (conv (d.symbolLen - 1) : Int64) : UInt8) else w.ct.tableSymbol.data[k]!) ∧ v = { w with ct := { w.ct with tableSymbol := t } } ∧ h' = h - 1 ∧ a' = b) ∨
      ¬ d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! = -1 ∧ ∃ (_ : Int16) (b : Slice Int16), (b.data.size = a.data.size ∧ ∀ k : Nat, b.data[k]! = if k = (conv (d.symbolLen - 1) + 1 : Int64).toInt.toNat then
        a.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! + d.norm.data[(conv (d.symbolLen - 1) : Int64).toInt.toNat]! else a.data[k]!) ∧ v = d ∧ h' = h ∧ a' = b)
    (q' : same d0 d) (z : sized d) (g : sums d a i) (l : lows d i h) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) (h2 : ¬ i < xs.len) {e : fseEncoder} (ls : (xs.data.size : Int) = (e.symbolLen - 1).toNat) (q : same d0 e) (k : aside d0 d) :
    aside d0 v ∧ same d0 v ∧ sized v ∧ sums v a' (conv v.symbolLen) ∧ lows v (conv v.symbolLen) h' := by
  rcases o with ⟨x, _, b, ⟨hb, eb⟩, _, rfl, t, ⟨ht, et⟩, rfl, rfl, rfl⟩ | ⟨x, _, b, ⟨hb, eb⟩, rfl, rfl, rfl⟩
  · exact ⟨k, q', mid_low hv q' z g l h0 h1 h2 ls q x hb eb ht et⟩
  · exact ⟨k, q', z, mid_other hv q' z g l h0 h1 h2 ls q x hb eb⟩
/-- Go's check of the sum holds. -/
theorem check_of (hv : valid d0) (q : same d0 v) (g : sums v a (conv v.symbolLen)) : (conv (a.data[(conv v.symbolLen : Int64).toInt.toNat]!) : UInt32) = ts d0 := by
  have w := valid_same hv q
  have c := g.2 _ (Nat.le_refl _)
  change _ = (first (pr v) (conv v.symbolLen : Int64).toInt.toNat : Int) at c
  have f : first (pr v) (pr v).length = 2 ^ v.actualTableLog.toNat := w.2.2.first_all
  rw [len_i w, f] at c
  apply UInt32.toNat_inj.1
  rw [ts_nat hv q, len_i w, conv16i_32 (by omega), c]; exact Int.toNat_natCast _

/-! ### The second loop -/
/-- `zeroBits` may be set, and nothing else. -/
theorem zero_of {s x : Option fseEncoder} {b : Prop} (o : (b ∧ ∃ v, s = some v ∧ x = some { v with zeroBits := true }) ∨ ¬ b ∧ x = s) (n : ¬ s = none) (q : same d0 (s.getD default)) (z : sized (s.getD default))
    (g : going (s.getD default) i 0 h p) (f : free (s.getD default) i 0 p) : ¬ x = none ∧ same d0 (x.getD default) ∧ sized (x.getD default) ∧ going (x.getD default) i 0 h p ∧ free (x.getD default) i 0 p := by
  rcases o with ⟨-, v, rfl, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨by simp, q, z, g, f⟩
  · exact ⟨n, q, z, g, f⟩
variable {r : Int16}
/-- What the loops over the cells of symbol `i` know. -/
theorem cell_facts (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt) (hr : r < xs.data[i.toInt.toNat]!) :
    i.toInt.toNat < v.symbolLen.toNat ∧ i.toInt < 255 ∧ (xs.data[i.toInt.toNat]!).toInt = (pr v).getD i.toInt.toNat 0 ∧ r.toInt.toNat < ((pr v).getD i.toInt.toNat 0).toNat ∧ (r + 1).toInt.toNat = r.toInt.toNat + 1 ∧ (r + 1).toInt = r.toInt + 1 := by
  have k := (valid_same hv q').nums
  have n := q.nums.1; have n' := q'.nums.1
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := v) hv b ls (Nat.le_refl _) q q' i1
  rw [Int16.lt_iff_toInt_lt] at hr
  have := (xs.data[i.toInt.toNat]!).toInt_lt
  have s : (r + 1).toInt = r.toInt + 1 := by rw [add16] <;> rw [show (1 : Int16).toInt = 1 from rfl] <;> omega
  omega
theorem pos_lt (hr : r < xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt)
    (z : sized v) (g : going v i r h p) : (conv p : Int64).toInt < (v.ct.tableSymbol.data.size : Int) := by
  obtain ⟨j, g⟩ := g.pr
  have : p.toNat < 2 ^ v.actualTableLog.toNat := by rw [g.pos]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [conv32_i, z.1]; omega
theorem put_of {t : Slice UInt8} {s : UInt32} (hr : r < xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt)
 (g : going v i r h p) (f : free v i r p) (hs : steps (ts d0) s) (ht : t.data.size = v.ct.tableSymbol.data.size)
    (et : ∀ k : Nat, t.data[k]! = if k = (conv p : Int64).toInt.toNat then (conv i : UInt8) else v.ct.tableSymbol.data[k]!) :
    gone { v with ct := { v.ct with tableSymbol := t } } i r h ((p + s) &&& (ts d0 - 1)) := by
  obtain ⟨c1, c2, c3, -⟩ := cell_facts hv b ls q q' h0 hi r0 hr
  have e := ts_nat hv q'
  have hs : s.toNat = step (ts d0).toNat := hs
  exact gone_of (valid_same hv q') g f c1 c3 hr r0 (convi_8 h0 (by omega)) (by rw [hs, e]) e ht et
theorem on_of {s : UInt32} (hr : r < xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt)
 (hs : steps (ts d0) s) (g : gone v i r h p) (c : h < p) :
    gone v i r h ((p + s) &&& (ts d0 - 1)) ∧ (encgo.rest v ((p + s) &&& (ts d0 - 1))).toNat < (encgo.rest v p).toNat := by
  obtain ⟨c1, c2, c3, c4, -⟩ := cell_facts hv b ls q q' h0 hi r0 hr
  have e := ts_nat hv q'
  have hs : s.toNat = step (ts d0).toNat := hs
  obtain ⟨a1, a2, a3⟩ := gone_on (valid_same hv q') g c c1 c4 (by rw [hs, e]) e
  exact ⟨a1, by omega⟩
theorem end_of (hr : r < xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt)
 (g : gone v i r h p) (c : ¬ h < p) : going v i (r + 1) h p ∧ free v i (r + 1) p := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := cell_facts hv b ls q q' h0 hi r0 hr
  exact gone_end (valid_same hv q') g c c1 c4 c5
theorem count_of (hr : r < xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt) :
    0 ≤ (r + 1).toInt ∧ (r + 1).toInt ≤ (xs.data[i.toInt.toNat]!).toInt ∧ ((xs.data[i.toInt.toNat]!).toInt - (r + 1).toInt).toNat < ((xs.data[i.toInt.toNat]!).toInt - r.toInt).toNat := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cell_facts hv b ls q q h0 hi r0 hr
  omega
theorem next_of (hr : ¬ r < xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt)
 (r1 : r.toInt ≤ (xs.data[i.toInt.toNat]!).toInt ∨ r.toInt = 0) (g : going v i r h p) (f : free v i r p) : going v (i + 1) 0 h p ∧ free v (i + 1) 0 p := by
  have k := (valid_same hv q').nums; have n := q.nums.1; have n' := q'.nums.1
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := v) hv b ls (Nat.le_refl _) q q' i1
  rw [Int16.lt_iff_toInt_lt] at hr
  have s := next_int h0 (by omega)
  exact going_next g f (by omega) (by omega)
/-- After a loop over all symbols. -/
theorem all_of {ys : Slice Int16} (hv : valid d0) (ls : (ys.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt ys.len) (h2 : ¬ i < ys.len) : i.toInt.toNat = v.symbolLen.toNat := by
  have n := q.nums.1; have n' := q'.nums.1
  rw [Int64.lt_iff_toInt_lt, len_int] at h2; rw [len_int] at h1; omega
theorem table_of (g : going v i 0 h p) (f : free v i 0 p) (h2 : ¬ i < xs.len) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) :
    p = 0 ∧ encgo.spread v := spread_of (valid_same hv q') g f (all_of hv ls q q' h0 h1 h2)

/-! ### The state table -/
theorem placed_begin {x : Int16} (e : ∀ k : Nat, a'.data[k]! = if k = (conv d.symbolLen : Int64).toInt.toNat then x else a.data[k]!) (hv : valid d0) (g : sums d a (conv d.symbolLen)) (q : same d0 d) (q' : same d0 v) (hs : a'.data.size = a.data.size)
 : placed v a' 0 :=
  placed_start (valid_same hv q) (same_of q q') g hs (by rw [conv16_i]; exact Int.toNat_natCast _) e
theorem cell_lt (z : sized d) (q : same d0 d) (q' : same d0 v) (hi : i < d.ct.tableSymbol.len) (h0 : 0 ≤ i.toInt) : i.toInt.toNat < 2 ^ d.actualTableLog.toNat ∧ i.toInt.toNat < 2 ^ v.actualTableLog.toNat ∧ i.toInt < d.ct.tableSymbol.data.size := by
  have n := q.2.1; have n' := q'.2.1
  rw [Int64.lt_iff_toInt_lt, len_int] at hi
  have := z.1; rw [n'.trans n.symm]; omega
theorem place_idx' (hv : valid d0) (g : placed v a i) (sp : spread d) (z : sized d) (z' : sized v) (q : same d0 d) (q' : same d0 v) (hi : i < d.ct.tableSymbol.len) (h0 : 0 ≤ i.toInt) :
    (conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt < (a.data.size : Int) ∧ 0 ≤ (conv (a.data[(conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat]!) : Int64).toInt ∧
    (conv (a.data[(conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat]!) : Int64).toInt < (v.ct.stateTable.data.size : Int) := by
  obtain ⟨u1, u2, u3⟩ := cell_lt z q q' hi h0
  have w := valid_same hv q'
  obtain ⟨s, l, c, bf, ft⟩ := placed_at w g u2 (spread_get z (same_of q q') sp u1)
  have k := w.nums
  rw [conv16i_i, c, z'.2.1, conv8_i]; omega
theorem placed_next {t : Slice UInt16} (hv : valid d0) (g : placed v a i) (sp : spread d) (z : sized d) (z' : sized v) (q : same d0 d) (q' : same d0 v) (hi : i < d.ct.tableSymbol.len) (h0 : 0 ≤ i.toInt) (ht : t.data.size = v.ct.stateTable.data.size)
    (e : ∀ k : Nat, t.data[k]! = if k = (conv (a.data[(conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat]!) : Int64).toInt.toNat then (conv ((conv (ts d0) : Int64) + i) : UInt16) else v.ct.stateTable.data[k]!)
    (ha : a'.data.size = a.data.size) (e' : ∀ k : Nat, a'.data[k]! = if k = (conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat then a.data[(conv (d.ct.tableSymbol.data[i.toInt.toNat]!) : Int64).toInt.toNat]! + 1 else a.data[k]!) :
    placed { v with ct := { v.ct with stateTable := t } } a' (i + 1) := by
  obtain ⟨u1, u2, u3⟩ := cell_lt z q q' hi h0
  have w := valid_same hv q'
  have p := pow_le w
  exact placed_step w z' g u2 h0 (by rw [next_int h0 (by omega)]; omega) (spread_get z (same_of q q') sp u1) (ts_nat hv q') ht e ha e'
theorem filed_end (h2 : ¬ i < d.ct.tableSymbol.len) (g : placed v a i) (z : sized d) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt d.ct.tableSymbol.len) : filed v := by
  have n := q.2.1; have n' := q'.2.1; have := z.1
  rw [Int64.lt_iff_toInt_lt, len_int] at h2; rw [len_int] at h1
  exact filed_of g (by rw [n'.trans n.symm]; omega)

/-! ### The last loop -/
theorem skip_of {n : Int16} (x : xs.data[i.toInt.toNat]! = 0) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g : entries v i n) : entries v (i + 1) n := by
  have k := (valid_same hv q').nums; have n := q.nums.1; have n' := q'.nums.1
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have s := next_int h0 (by omega)
  exact entries_skip (valid_same hv q') g (by omega) (by omega) (head_val hv b ls (Nat.le_refl _) q q' i1) x
/-- Go writes the two numbers one after the other. -/
theorem two_writes {α : Type} [Inhabited α] {t t' u : Slice α} {k : Nat} {x y : α} (hk : k < t.data.size) (h1 : t'.data.size = t.data.size) (e1 : ∀ j : Nat, t'.data[j]! = if j = k then x else t.data[j]!) (h2 : u.data.size = t'.data.size)
    (e2 : ∀ j : Nat, u.data[j]! = if j = k then y else t'.data[j]!) : u.data.size = t.data.size ∧ ∀ j : Nat, u.data[j]! = if j = k then y else t.data[j]! := by
  refine ⟨h2.trans h1, fun j => ?_⟩
  rw [e2]; split
  · rfl
  · rename_i c; rw [e1, ite_eq_right c]
/-- The entry of a symbol with one cell. -/
theorem one_entry {w : fseEncoder} {n : Int16} (x : xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1) (b : begins d.norm xs) (hv : valid d0) (qw : same d0 w)
    (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g1 : n.toInt = (first (pr v) i.toInt.toNat : Nat)) :
    (n + 1).toInt = n.toInt + cells (xs.data[i.toInt.toNat]!).toInt ∧ Zstd.Enc.Entry v.actualTableLog.toNat (cells (xs.data[i.toInt.toNat]!).toInt) (first (pr v) i.toInt.toNat)
      ((conv w.actualTableLog : UInt32) <<< 16 - (if w.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat w.actualTableLog.toNat else 0)).toNat (n - 1).toInt := by
  have w' := valid_same hv q'
  have k := w'.nums; have m := q.nums.1; have m' := q'.nums.1; have p := pow_le w'
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := v) hv b ls (Nat.le_refl _) q q' i1
  have c : cells (xs.data[i.toInt.toNat]!).toInt = 1 := by rcases x with x | x <;> rw [x] <;> rfl
  have fit := w'.2.2.first_fit (i := i.toInt.toNat) (show _ < (pr v).length by omega)
  change first (pr v) i.toInt.toNat + cells ((pr v).getD i.toInt.toNat 0) ≤ _ at fit
  rw [← y, c] at fit
  have one : (1 : Int16).toInt = 1 := rfl
  rw [c]
  refine ⟨by rw [add16] <;> rw [one] <;> omega, ?_, by rw [sub16] <;> rw [one] <;> omega⟩
  rw [ite_eq_left rfl]
  have l := q'.2.1; have l' := qw.2.1
  have e : (if w.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat w.actualTableLog.toNat else 0).toNat = 2 ^ v.actualTableLog.toNat := ts_nat (d0 := w) (valid_same hv qw) (same_of qw q')
  have e' : ((conv w.actualTableLog : UInt32) <<< 16).toNat = 65536 * v.actualTableLog.toNat := by
    rw [UInt32.toNat_shiftLeft, conv8_32, l', ← l, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftLeft_eq]; omega
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e, e']; omega), e, e']
/-- One cell. -/
theorem one_of {w : fseEncoder} {t u : Slice symbolTransform} {n : Int16} {f1 : Int16} {o1 o2 : UInt8}
    (e2 : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { deltaNbBits := (t.data[i.toInt.toNat]!).deltaNbBits, deltaFindState := n - 1, outBits := o2 } else t.data[k]!)
    (e1 : ∀ k : Nat, t.data[k]! = if k = i.toInt.toNat then { deltaNbBits := (conv w.actualTableLog : UInt32) <<< 16 - (if w.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat w.actualTableLog.toNat else 0), deltaFindState := f1, outBits := o1 } else v.ct.symbolTT.data[k]!)
    (x : xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1) (b : begins d.norm xs) (hv : valid d0) (qw : same d0 w) (h1 : t.data.size = v.ct.symbolTT.data.size) (h2 : u.data.size = t.data.size)
    (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (z : sized v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g : entries v i n) : entries { v with ct := { v.ct with symbolTT := u } } (i + 1) (n + 1) := by
  have w' := valid_same hv q'
  have k := w'.nums; have m := q.nums.1; have m' := q'.nums.1
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  obtain ⟨u1, u2⟩ := two_writes (k := i.toInt.toNat) (by have := z.2.2; omega) h1 e1 h2 e2
  have tb := e1 i.toInt.toNat
  rw [ite_eq_left rfl] at tb
  obtain ⟨t1, t2⟩ := one_entry x b hv qw ls q q' h0 hi g.pr.1
  exact entries_step w' z g (by omega) (by rw [next_int h0 (by omega)]; omega) (head_val hv b ls (Nat.le_refl _) q q' i1) u1 u2 t1 (by rw [tb]; exact t2)
/-- The argument of `highBit`. -/
theorem high_arg (x : ¬ (xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1)) (x0 : ¬ xs.data[i.toInt.toNat]! = 0) (b : begins d.norm xs) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) :
    2 ≤ (xs.data[i.toInt.toNat]!).toInt ∧ (xs.data[i.toInt.toNat]!).toInt ≤ 2 ^ d.actualTableLog.toNat ∧ (conv (xs.data[i.toInt.toNat]! - 1) : UInt32).toNat = (xs.data[i.toInt.toNat]!).toInt.toNat - 1 := by
  have w' := valid_same hv q
  have k := w'.nums; have p := pow_le w'
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := d) hv b ls (Nat.le_refl _) q q i1
  have ge := w'.2.2.ge i.toInt.toNat
  change -1 ≤ (pr d).getD i.toInt.toNat 0 at ge
  rw [int16_eq] at x0; rw [int16_eq, int16_eq] at x
  have a0 : (0 : Int16).toInt = 0 := rfl; have a1 : (1 : Int16).toInt = 1 := rfl; have a2 : (-1 : Int16).toInt = -1 := rfl
  have fit := w'.2.2.first_fit (i := i.toInt.toNat) (show _ < (pr d).length by omega)
  change first (pr d) i.toInt.toNat + cells ((pr d).getD i.toInt.toNat 0) ≤ _ at fit
  rw [← y, cells_other (by omega)] at fit
  have e : (xs.data[i.toInt.toNat]! - 1).toInt = (xs.data[i.toInt.toNat]!).toInt - 1 := by rw [sub16] <;> rw [a1] <;> omega
  refine ⟨by omega, ?_, by rw [conv16i_32 (by omega), e]; omega⟩
  have : (xs.data[i.toInt.toNat]!).toInt ≤ ((2 ^ d.actualTableLog.toNat : Nat) : Int) := by omega
  simpa using this
theorem high_lt (x : ¬ (xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1)) (x0 : ¬ xs.data[i.toInt.toNat]! = 0) (b : begins d.norm xs) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) :
    ¬ (((conv (xs.data[i.toInt.toNat]! - 1) : UInt32).toNat : Nat) : Int) = 0 ∧ (((conv (xs.data[i.toInt.toNat]! - 1) : UInt32).toNat : Nat) : Int) < 65536 := by
  obtain ⟨a1, a2, a3⟩ := high_arg x x0 b hv ls q h0 hi
  have := (xs.data[i.toInt.toNat]!).toInt_lt
  rw [a3]; omega
/-- The entry of a symbol with more than one. -/
theorem more_entry {w : fseEncoder} {n : Int16} {hb : UInt32} (x : ¬ (xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1)) (x0 : ¬ xs.data[i.toInt.toNat]! = 0) (lg : logOf (conv (xs.data[i.toInt.toNat]! - 1)) hb)
    (b : begins d.norm xs) (hv : valid d0) (qw : same d0 w)
    (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g1 : n.toInt = (first (pr v) i.toInt.toNat : Nat)) :
    (n + xs.data[i.toInt.toNat]!).toInt = n.toInt + cells (xs.data[i.toInt.toNat]!).toInt ∧ Zstd.Enc.Entry v.actualTableLog.toNat (cells (xs.data[i.toInt.toNat]!).toInt) (first (pr v) i.toInt.toNat)
      (((conv w.actualTableLog : UInt32) - hb) <<< 16 - (if ((conv w.actualTableLog : UInt32) - hb).toNat < 32 then (conv (xs.data[i.toInt.toNat]!) : UInt32) <<< UInt32.ofNat ((conv w.actualTableLog : UInt32) - hb).toNat else 0)).toNat
      (n - xs.data[i.toInt.toNat]!).toInt := by
  have w' := valid_same hv q'
  have k := w'.nums; have m := q.nums; have m' := q'.nums.1; have p := pow_le w'
  obtain ⟨a1, a2, a3⟩ := high_arg x x0 b hv ls q h0 hi
  have lg : hb.toNat = if (conv (xs.data[i.toInt.toNat]! - 1) : UInt32) = 0 then _ else _ := lg
  rw [ite_eq_right fun z => by rw [z] at a3; change 0 = _ at a3; omega, a3] at lg
  rw [q.2.1, ← q'.2.1] at a2
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  have y := head_val (v := v) hv b ls (Nat.le_refl _) q q' i1
  have c : cells (xs.data[i.toInt.toNat]!).toInt = (xs.data[i.toInt.toNat]!).toInt.toNat := cells_other (by omega)
  have fit := w'.2.2.first_fit (i := i.toInt.toNat) (show _ < (pr v).length by omega)
  change first (pr v) i.toInt.toNat + cells ((pr v).getD i.toInt.toNat 0) ≤ _ at fit
  rw [← y, c] at fit
  have l := q'.2.1; have l' := qw.2.1
  generalize hX : xs.data[i.toInt.toNat]! = X at *
  rw [c]
  refine ⟨by rw [add16] <;> omega, ?_, by rw [sub16] <;> omega⟩
  have lt : hb.toNat < v.actualTableLog.toNat := by rw [lg]; exact (Nat.log2_lt (by omega)).2 (by omega)
  have e : ((conv w.actualTableLog : UInt32) - hb).toNat = v.actualTableLog.toNat - (X.toInt.toNat - 1).log2 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, conv8_32, l', ← l]; omega), conv8_32, l', ← l, lg]
  have pw : X.toInt.toNat * 2 ^ (v.actualTableLog.toNat - (X.toInt.toNat - 1).log2) ≤ 1024 := by
    have h2 := Nat.lt_log2_self (n := X.toInt.toNat - 1)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (show X.toInt.toNat ≤ 2 ^ ((X.toInt.toNat - 1).log2 + 1) by omega)) ?_
    rw [← Nat.pow_add, show (X.toInt.toNat - 1).log2 + 1 + (v.actualTableLog.toNat - (X.toInt.toNat - 1).log2) = v.actualTableLog.toNat + 1 by omega, Nat.pow_succ]; omega
  rw [ite_eq_left (show ((conv w.actualTableLog : UInt32) - hb).toNat < 32 by omega)]
  have e1' : (((conv w.actualTableLog : UInt32) - hb) <<< 16).toNat = 65536 * (v.actualTableLog.toNat - (X.toInt.toNat - 1).log2) := by
    rw [UInt32.toNat_shiftLeft, e, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftLeft_eq]; omega
  have e2' : ((conv X : UInt32) <<< UInt32.ofNat ((conv w.actualTableLog : UInt32) - hb).toNat).toNat = X.toInt.toNat * 2 ^ (v.actualTableLog.toNat - (X.toInt.toNat - 1).log2) := by
    rw [UInt32.toNat_shiftLeft, conv16i_32 (by omega), UInt32.toNat_ofNat', Nat.shiftLeft_eq, e, Nat.mod_eq_of_lt (a := v.actualTableLog.toNat - _) (by omega), Nat.mod_eq_of_lt (a := v.actualTableLog.toNat - _) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e1', e2']; omega), e1', e2', ite_eq_right (show ¬ X.toInt.toNat = 1 by omega)]
/-- More than one. -/
theorem more_of {w : fseEncoder} {t u : Slice symbolTransform} {n : Int16} {f1 : Int16} {o1 o2 : UInt8} {hb : UInt32}
    (e2 : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { deltaNbBits := (t.data[i.toInt.toNat]!).deltaNbBits, deltaFindState := n - xs.data[i.toInt.toNat]!, outBits := o2 } else t.data[k]!)
    (e1 : ∀ k : Nat, t.data[k]! = if k = i.toInt.toNat then { deltaNbBits := ((conv w.actualTableLog : UInt32) - hb) <<< 16 - (if ((conv w.actualTableLog : UInt32) - hb).toNat < 32 then (conv (xs.data[i.toInt.toNat]!) : UInt32) <<< UInt32.ofNat ((conv w.actualTableLog : UInt32) - hb).toNat else 0), deltaFindState := f1, outBits := o1 } else v.ct.symbolTT.data[k]!)
    (x : ¬ (xs.data[i.toInt.toNat]! = -1 ∨ xs.data[i.toInt.toNat]! = 1)) (x0 : ¬ xs.data[i.toInt.toNat]! = 0) (lg : logOf (conv (xs.data[i.toInt.toNat]! - 1)) hb) (b : begins d.norm xs) (hv : valid d0) (qw : same d0 w)
    (h1 : t.data.size = v.ct.symbolTT.data.size) (h2 : u.data.size = t.data.size)
    (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (z : sized v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (g : entries v i n) : entries { v with ct := { v.ct with symbolTT := u } } (i + 1) (n + xs.data[i.toInt.toNat]!) := by
  have w' := valid_same hv q'
  have k := w'.nums; have m := q.nums.1; have m' := q'.nums.1
  obtain ⟨i1, i2⟩ := idx h0 hi (Nat.le_refl _)
  obtain ⟨u1, u2⟩ := two_writes (k := i.toInt.toNat) (by have := z.2.2; omega) h1 e1 h2 e2
  have tb := e1 i.toInt.toNat
  rw [ite_eq_left rfl] at tb
  obtain ⟨t1, t2⟩ := more_entry x x0 lg b hv qw ls q q' h0 hi g.pr.1
  exact entries_step w' z g (by omega) (by rw [next_int h0 (by omega)]; omega) (head_val hv b ls (Nat.le_refl _) q q' i1) u1 u2 t1 (by rw [tb]; exact t2)
/-- The check of the total holds. -/
theorem total_of {n : Int16} (g : entries v i n) (h2 : ¬ i < xs.len) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) : n = (conv (ts d0) : Int16) := by
  have w' := valid_same hv q'
  have a := entries_all w' g (all_of hv ls q q' h0 h1 h2)
  have p := pow_le w'
  have t := ts_nat hv q'
  apply int16_eq.2
  rw [a, conv32_16i (by omega), t]; simp
theorem done_of {n : Int16} (g : entries v i n) (h2 : ¬ i < xs.len) (f : filed v) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : same d0 d) (q' : same d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) : encodes v :=
  encodes_of (valid_same hv q') f g (all_of hv ls q q' h0 h1 h2)
end encgo
