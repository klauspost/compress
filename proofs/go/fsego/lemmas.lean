import fsego.fsego_gen
import Bridge.NumInt
import Bridge.TurnsFacts
/-! What the loops of fse's `buildDtable` keep. -/
open Go2Lean Std.WP Bridge
set_option linter.unusedVariables false
namespace fsego
open Zstd.Input hiding num
open Zstd.Fse
/-- The probabilities, as the assembly proofs have them, and the symbols in the table. -/
abbrev pr (d : Scratch) : List Int := (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat
abbrev sy (d : Scratch) : List Nat := d.decTable.data.toList.map (·.symbol.toNat)
/-- Go's `tableSize`. -/
abbrev ts (d : Scratch) : UInt32 := if d.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat d.actualTableLog.toNat else 0
abbrev ts16 (d : Scratch) : UInt16 := if d.actualTableLog.toNat < 16 then (1 : UInt16) <<< UInt16.ofNat d.actualTableLog.toNat else 0
variable {d0 d v : Scratch} {xs : Slice Int16} {nx nx' : Slice UInt16} {t : Slice decSymbol} {i r : Int64} {h p s : UInt32}

/-! ### Numbers -/
theorem get_sym {k : Nat} (h : k < t.data.size) : (t.data.toList.map (·.symbol.toNat)).getD k 0 = (t.data[k]!).symbol.toNat := by simp [List.getD_eq_getElem?_getD, h]
theorem valid.nums (h : valid d) : d.norm.data.size = 256 ∧ 1 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ 256 ∧ 5 ≤ d.actualTableLog.toNat ∧ d.actualTableLog.toNat ≤ 9 ∧ (pr d).length = d.symbolLen.toNat ∧
    32 ≤ 2 ^ d.actualTableLog.toNat ∧ 2 ^ d.actualTableLog.toNat ≤ 512 := by
  obtain ⟨h1, h2, h3⟩ := h
  have l : (pr d).length = d.symbolLen.toNat := by simp only [pr, List.length_take, List.length_map, Array.length_toList]; omega
  refine ⟨h1, ?_, h2, h3.log.1, h3.log.2, l, h3.size.1, h3.size.2.1⟩
  have s := h3.sum
  have p := Nat.two_pow_pos d.actualTableLog.toNat
  rcases Nat.eq_zero_or_pos d.symbolLen.toNat with e | e
  · rw [e, List.take_zero] at s; simp only [List.map_nil, List.sum_nil] at s; omega
  · exact e
theorem kept.pr (q : kept d v) : pr v = pr d := by unfold fsego.pr; rw [q.1, q.2.2.1]
theorem kept.log (q : kept d v) : v.actualTableLog.toNat = d.actualTableLog.toNat := by rw [q.2.1]
theorem kept.len (q : kept d v) : v.symbolLen.toNat = d.symbolLen.toNat := by rw [q.1]
theorem valid_kept (hv : valid d) (q : kept d v) : valid v := by obtain ⟨a, b, c, -⟩ := q; unfold fsego.valid at *; rw [a, b, c]; exact hv
theorem kept_table (q : kept d v) : kept d { v with decTable := t } := q
theorem kept_zero {b : Bool} (q : kept d v) : kept d { v with zeroBits := b } := q
theorem kept_both {b : Bool} : kept d { d with decTable := t, zeroBits := b } := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ts_nat (hv : valid d) : (ts d).toNat = 2 ^ d.actualTableLog.toNat := by
  obtain ⟨-, -, -, a, b, -, -, c⟩ := hv.nums
  unfold ts; rw [ite_eq_left (by omega), UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := d.actualTableLog.toNat) (by omega), Nat.mod_eq_of_lt (a := d.actualTableLog.toNat) (by omega), show (1 : UInt32).toNat = 1 from rfl]; omega
theorem ts16_nat (hv : valid d) : (ts16 d).toNat = 2 ^ d.actualTableLog.toNat := by
  obtain ⟨-, -, -, a, b, -, -, c⟩ := hv.nums
  unfold ts16; rw [ite_eq_left (by omega), UInt16.toNat_shiftLeft, UInt16.toNat_ofNat', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := d.actualTableLog.toNat) (by omega), Nat.mod_eq_of_lt (a := d.actualTableLog.toNat) (by omega), show (1 : UInt16).toNat = 1 from rfl]; omega
theorem mask_nat (hv : valid d) : (ts d - 1).toNat = 2 ^ d.actualTableLog.toNat - 1 := by
  have a := ts_nat hv; have := hv.nums
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, a]; show 1 ≤ _; omega), a]; rfl
theorem ts_le (hv : valid d) : ((ts d).toNat : Int) ≤ 512 := by have := hv.nums; rw [ts_nat hv]; omega
theorem size_of (hv : valid d) (h : (t.data.size : Int) = (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0).toInt) : t.data.size = 2 ^ d.actualTableLog.toNat := by
  have := hv.nums; rw [shift_int (by omega)] at h; exact Int.ofNat.inj h
/-- What `head` gives. -/
theorem begins.get {a : Slice Int16} {k : Nat} (b : begins a xs) (hk : k < xs.data.size) (ha : k < a.data.size) : xs.data[k]! = a.data[k]! := by
  have e := congrArg (fun l => l[k]?) (show xs.data.toList = a.data.toList.take xs.data.size from b)
  rw [List.getElem?_take_of_lt hk] at e
  simpa [hk, ha] using e
theorem begins_of {a : Slice Int16} {n : UInt16} (e : ∀ k : Nat, k < xs.data.size → xs.data[k]! = a.data[(Int64.toInt 0).toNat + k]!) (l : (xs.data.size : Int) = (conv n : Int64).toInt - Int64.toInt 0) (ha : (a.data.size : Int) = 256) (hn : (n.toNat : Int) ≤ 256) : begins a xs := by
  rw [conv16_i, show Int64.toInt 0 = 0 from rfl] at l
  refine List.ext_getElem? fun k => ?_
  by_cases c : k < xs.data.size
  · have := e k c
    rw [show (Int64.toInt 0).toNat + k = k from Nat.zero_add k] at this
    rw [List.getElem?_take_of_lt c]
    simpa [c, show k < a.data.size by omega] using this
  · rw [List.getElem?_eq_none (by simpa using c), List.getElem?_eq_none (by rw [List.length_take]; omega)]
theorem head_val {k : Nat} (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (hk : k < xs.data.size) : (xs.data[k]!).toInt = (pr v).getD k 0 := by
  have w := (valid_kept hv q).nums
  rw [q'.pr, ← q.pr, b.get hk (by omega)]
  simp [pr, List.getD_eq_getElem?_getD, show k < d.symbolLen.toNat by omega, show k < d.norm.data.size by omega]
/-- In a loop over the symbols. -/
theorem at_sym (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) :
    i.toInt.toNat < (pr v).length ∧ i.toInt.toNat < 256 ∧ i.toInt < 256 ∧ (xs.data[i.toInt.toNat]!).toInt = (pr v).getD i.toInt.toNat 0 ∧ (i + 1).toInt.toNat = i.toInt.toNat + 1 ∧ (conv i : UInt8).toNat = i.toInt.toNat ∧ -1 ≤ (pr v).getD i.toInt.toNat 0 ∧
    cells ((pr v).getD i.toInt.toNat 0) ≤ 2 ^ v.actualTableLog.toNat := by
  have w := valid_kept hv q'
  have n := w.nums; have e := q.len; have e' := q'.len
  rw [Int64.lt_iff_toInt_lt, len_int] at hi
  have s := next_int h0 (by omega)
  exact ⟨by omega, by omega, by omega, head_val hv b ls q q' (by omega), by omega, convi_8 h0 (by omega), w.2.2.ge _, w.2.2.le (i := i.toInt.toNat) (show _ < (pr v).length by omega)⟩
/-- After a loop over all symbols. -/
theorem all_of (h2 : ¬ i < xs.len) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) : i.toInt.toNat = (pr v).length := by
  have n := (valid_kept hv q').nums; have e := q.len; have e' := q'.len
  rw [Int64.lt_iff_toInt_lt, len_int] at h2; rw [len_int] at h1; omega

/-! ### The first loop -/
theorem lows.pr (g : lows d i h) : Lows d.actualTableLog.toNat (pr d) i.toInt.toNat (sy d) h.toNat := g
theorem counts.pr (g : counts d nx i) : nx.data.size = 256 ∧ ∀ k, k < i.toInt.toNat → (nx.data[k]!).toNat = cells ((pr d).getD k 0) := g
theorem lows_start {b : Bool} (hs : (t.data.size : Int) = (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0).toInt) (hv : valid d) : lows { d with decTable := t, zeroBits := b } 0 (ts d - 1) := by
  have l : (sy { d with decTable := t, zeroBits := b }).length = 2 ^ d.actualTableLog.toNat := by simpa using size_of hv hs
  have := Lows.start (c := pr d) l hv.nums.2.2.2.2.1
  rw [← mask_nat hv] at this; exact this
theorem counts_start (h : (nx.data.size : Int) = Int64.toInt 256) : counts d nx 0 := ⟨Int.ofNat.inj h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
theorem small_start : small d 0 := fun _ k hk => absurd hk (Nat.not_lt_zero k)
/-- A symbol below 1. -/
theorem loop_high (x : xs.data[i.toInt.toNat]! = -1) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (l : lows v i h) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) :
    (conv h : Int64).toInt < (v.decTable.data.size : Int) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := at_sym hv b ls q q' h0 hi
  have w := valid_kept hv q'
  have n := w.nums
  rw [x] at a4
  have hh := l.pr.at w.2.2 h.toNat_lt a1 a4.symm
  have sz : v.decTable.data.size = 2 ^ v.actualTableLog.toNat := by simpa using l.size
  rw [conv32_i]; omega
theorem loop_low {a : UInt16} {o : UInt8} (x : xs.data[i.toInt.toNat]! = -1) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (l : lows v i h) (c : counts v nx i) (m : small v i) (h0 : 0 ≤ i.toInt) (hi : i < xs.len)
    (ht : t.data.size = v.decTable.data.size) (et : ∀ k : Nat, t.data[k]! = if k = (conv h : Int64).toInt.toNat then { newState := a, symbol := conv i, nbBits := o } else v.decTable.data[k]!)
    (hn : nx'.data.size = nx.data.size) (en : ∀ k : Nat, nx'.data[k]! = if k = i.toInt.toNat then 1 else nx.data[k]!) :
    lows { v with decTable := t } (i + 1) (h - 1) ∧ counts { v with decTable := t } nx' (i + 1) ∧ small { v with decTable := t } (i + 1) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := at_sym hv b ls q q' h0 hi
  have w := valid_kept hv q'
  have n := w.nums
  rw [x] at a4
  have a4 : (pr v).getD i.toInt.toNat 0 = -1 := a4.symm
  have l := l.pr
  have hh := l.at w.2.2 h.toNat_lt a1 a4
  have sz : v.decTable.data.size = 2 ^ v.actualTableLog.toNat := by simpa using l.size
  refine ⟨?_, ⟨hn.trans c.1, fun k hk => ?_⟩, fun hz k hk => ?_⟩
  · have := l.put (tab' := t.data.toList.map (·.symbol.toNat)) w.2.2 h.toNat_lt a1 a4 (by simpa using ht) fun k hk => by
      rw [get_sym (by omega), et, conv32_i, Int.toNat_natCast]
      split
      · exact a6
      · rw [get_sym (by omega)]
    show Lows _ _ (i + 1).toInt.toNat _ (h - 1).toNat
    rw [a5, UInt32.toNat_sub, Nat.add_comm (2 ^ 32 - _)]; exact this
  · change _ = cells ((pr v).getD k 0)
    rw [a5] at hk
    rw [en]; split
    · rename_i e; rw [e, a4]; rfl
    · exact c.2 k (by omega)
  · change 2 * (pr v).getD k 0 < (2 : Int) ^ v.actualTableLog.toNat
    rw [a5] at hk
    by_cases e : k = i.toInt.toNat
    · rw [e, a4]; have : (0 : Int) < 2 ^ v.actualTableLog.toNat := Int.pow_pos (by decide)
      omega
    · exact m hz k (by omega)
/-- Another symbol. -/
theorem loop_other {s x : Option Scratch}
    (o : ((if (d.actualTableLog - 1).toNat < 16 then (1 : Int16) <<< Int16.ofNat (d.actualTableLog - 1).toNat else 0) ≤ xs.data[i.toInt.toNat]! ∧ ∃ v, s = some v ∧ x = some { v with zeroBits := true }) ∨
      ¬ (if (d.actualTableLog - 1).toNat < 16 then (1 : Int16) <<< Int16.ofNat (d.actualTableLog - 1).toNat else 0) ≤ xs.data[i.toInt.toNat]! ∧ x = s)
    (y : ¬ xs.data[i.toInt.toNat]! = -1) (n : ¬ s = none) (hv : valid d) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q' : kept d (s.getD default)) (l : lows (s.getD default) i h) (c : counts (s.getD default) nx i)
    (m : small (s.getD default) i) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (hn : nx'.data.size = nx.data.size) (en : ∀ k : Nat, nx'.data[k]! = if k = i.toInt.toNat then conv xs.data[i.toInt.toNat]! else nx.data[k]!) :
    ¬ x = none ∧ kept d (x.getD default) ∧ lows (x.getD default) (i + 1) h ∧ counts (x.getD default) nx' (i + 1) ∧ small (x.getD default) (i + 1) := by
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 n
  simp only [Option.getD_some] at q' l c m
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := at_sym hv b ls ⟨rfl, rfl, rfl, rfl, rfl⟩ q' h0 hi
  have w := (valid_kept hv q').nums
  have y : ¬ (pr v).getD i.toInt.toNat 0 = -1 := by rw [← a4]; exact fun e => y (int16_eq.2 e)
  have cv : (conv xs.data[i.toInt.toNat]! : UInt16).toNat = cells ((pr v).getD i.toInt.toNat 0) := by
    rw [cells, ite_eq_right y, ← a4] at a8 ⊢
    rw [conv16i_16 (by omega)]
  have l' : lows v (i + 1) h := by
    show Lows _ _ (i + 1).toInt.toNat _ _
    rw [a5]; exact l.pr.skip y
  have c' : counts v nx' (i + 1) := by
    refine ⟨hn.trans c.1, fun k hk => ?_⟩
    change _ = cells ((pr v).getD k 0)
    rw [a5] at hk
    rw [en]; split
    · rename_i e; rw [e]; exact cv
    · exact c.2 k (by omega)
  rcases o with ⟨-, u, hu, rfl⟩ | ⟨o, rfl⟩
  · cases hu
    exact ⟨by simp, q', l', c', fun hz => by simp at hz⟩
  · refine ⟨n, q', l', c', fun hz k hk => ?_⟩
    change 2 * (pr v).getD k 0 < (2 : Int) ^ v.actualTableLog.toNat
    rw [a5] at hk
    by_cases e : k = i.toInt.toNat
    · rw [e, ← a4]
      have := half_int (x := d.actualTableLog) (by have := q'.log; omega)
      rw [Int16.le_iff_toInt_le, this] at o
      rw [q'.log]
      have p : (2 : Int) ^ d.actualTableLog.toNat = 2 * 2 ^ (d.actualTableLog.toNat - 1) := by rw [← Int.pow_succ']; congr 1; have := q'.log; omega
      omega
    · exact m hz k (by omega)
theorem smalls_of (m : small v i) (h2 : ¬ i < xs.len) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) : smalls v := by
  intro hz k
  have a := all_of h2 hv ls q q' h0 h1
  change 2 * (pr v).getD k 0 < (2 : Int) ^ v.actualTableLog.toNat
  by_cases c : k < i.toInt.toNat
  · exact m hz k c
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    have : (0 : Int) < 2 ^ v.actualTableLog.toNat := Int.pow_pos (by decide)
    simpa using this

/-! ### The second loop -/
theorem steps.nat (hs : steps (ts d0) s) (hv : valid d0) (q : kept d0 v) : s.toNat = step (2 ^ v.actualTableLog.toNat) := by
  rw [q.log, ← ts_nat hv]; exact hs
theorem mask_kept (hv : valid d0) (q : kept d0 v) : (ts d0 - 1).toNat = 2 ^ v.actualTableLog.toNat - 1 := by rw [q.log]; exact mask_nat hv
theorem going_start (h2 : ¬ i < xs.len) (l : lows v i h) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) : going v 0 0 h 0 := by
  have l := l.pr
  rw [all_of h2 hv ls q q' h0 h1] at l
  exact ⟨Goes.start l, Free.start⟩
/-- In the loop over the cells of a symbol. -/
theorem at_cell (hr : r < conv xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt) :
    r.toInt.toNat < ((pr v).getD i.toInt.toNat 0).toNat ∧ (r + 1).toInt = r.toInt + 1 ∧ r.toInt < (xs.data[i.toInt.toNat]!).toInt ∧ 0 < (others (pr v)).length := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := at_sym hv b ls q q' h0 hi
  have s := next_lt hr
  rw [Int64.lt_iff_toInt_lt, conv16i_i] at hr
  have k : r.toInt.toNat < ((pr v).getD i.toInt.toNat 0).toNat := by omega
  exact ⟨k, s, hr, by have := (others_at a1 k).2; omega⟩
theorem pos_lt (g : going v i r h p) : (conv p : Int64).toInt < (v.decTable.data.size : Int) := by
  have l := g.1.lt
  obtain ⟨⟨_, g⟩, -⟩ := g
  have sz : v.decTable.data.size = 2 ^ v.actualTableLog.toNat := by simpa using g.size
  rw [conv32_i, sz]; omega
theorem put_of {a : UInt16} {o : UInt8} (ht : t.data.size = v.decTable.data.size) (et : ∀ k : Nat, t.data[k]! = if k = (conv p : Int64).toInt.toNat then { newState := a, symbol := conv i, nbBits := o } else v.decTable.data[k]!)
    (hr : r < conv xs.data[i.toInt.toNat]!) (hs : steps (ts d0) s) (g : going v i r h p) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt) :
    gone { v with decTable := t } i r h ((p + s) &&& (ts d0 - 1)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := at_sym hv b ls q q' h0 hi
  obtain ⟨b1, b2, b3, b4⟩ := at_cell hr hv b ls q q' h0 hi r0
  have g1 := g.1
  have sz : v.decTable.data.size = 2 ^ v.actualTableLog.toNat := by obtain ⟨_, g⟩ := g1; simpa using g.size
  exact Goes.put (c := pr v) (tab' := t.data.toList.map (·.symbol.toNat)) (valid_kept hv q').2.2 g.1 g.2 a1 b1 (hs.nat hv q') (mask_kept hv q') rfl (by simpa using ht) fun k hk => by
    rw [get_sym (by omega), et, conv32_i, Int.toNat_natCast]
    split
    · exact a6
    · rw [get_sym (by omega)]
theorem on_of (hc : h < p) (g : gone v i r h p) (hr : r < conv xs.data[i.toInt.toNat]!) (hs : steps (ts d0) s) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt) :
    gone v i r h ((p + s) &&& (ts d0 - 1)) ∧ (fsego.rest v ((p + s) &&& (ts d0 - 1))).toNat < (fsego.rest v p).toNat := by
  obtain ⟨b1, b2, b3, b4⟩ := at_cell hr hv b ls q q' h0 hi r0
  obtain ⟨a, c⟩ := Goes.on (c := pr v) (valid_kept hv q').2.2 g (UInt32.lt_iff_toNat_lt.1 hc) h.toNat_lt b4 (hs.nat hv q') (mask_kept hv q') rfl
  refine ⟨a, ?_⟩
  show (Int.ofNat _).toNat < (Int.ofNat _).toNat
  exact c
theorem end_of (hc : ¬ h < p) (g : gone v i r h p) (hr : r < conv xs.data[i.toInt.toNat]!) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt) :
    going v i (r + 1) h p ∧ 0 ≤ (r + 1).toInt ∧ (r + 1).toInt ≤ (xs.data[i.toInt.toNat]!).toInt ∧ ((xs.data[i.toInt.toNat]!).toInt - (r + 1).toInt).toNat < ((xs.data[i.toInt.toNat]!).toInt - r.toInt).toNat := by
  obtain ⟨b1, b2, b3, b4⟩ := at_cell hr hv b ls q q' h0 hi r0
  have e : upto (pr v) i.toInt.toNat (r + 1).toInt.toNat = upto (pr v) i.toInt.toNat r.toInt.toNat + 1 := by unfold upto; omega
  have g : Goes v.actualTableLog.toNat (pr v) (upto (pr v) i.toInt.toNat (r + 1).toInt.toNat) (sy v) h.toNat p.toNat := by rw [e]; exact g
  exact ⟨⟨g, g.free (valid_kept hv q').2.2 (fun c => hc (UInt32.lt_iff_toNat_lt.2 c)) h.toNat_lt b4⟩, by omega, by omega, by omega⟩
theorem count_of (hr : r < conv xs.data[i.toInt.toNat]!) (r0 : 0 ≤ r.toInt) :
    0 ≤ (r + 1).toInt ∧ (r + 1).toInt ≤ (xs.data[i.toInt.toNat]!).toInt ∧ ((xs.data[i.toInt.toNat]!).toInt - (r + 1).toInt).toNat < ((xs.data[i.toInt.toNat]!).toInt - r.toInt).toNat := by
  have s := next_lt hr
  rw [Int64.lt_iff_toInt_lt, conv16i_i] at hr; omega
theorem next_of (hr : ¬ r < conv xs.data[i.toInt.toNat]!) (g : going v i r h p) (r1 : r.toInt = 0 ∨ r.toInt ≤ (xs.data[i.toInt.toNat]!).toInt) (hv : valid d0) (b : begins d.norm xs) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (hi : i < xs.len) (r0 : 0 ≤ r.toInt) :
    going v (i + 1) 0 h p := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := at_sym hv b ls q q' h0 hi
  rw [Int64.lt_iff_toInt_lt, conv16i_i] at hr
  have e : upto (pr v) (i + 1).toInt.toNat (Int64.toInt 0).toNat = upto (pr v) i.toInt.toNat r.toInt.toNat := by
    rw [a5, show (Int64.toInt 0).toNat = 0 from rfl, ← upto_next]; congr 1; omega
  unfold going at g ⊢
  change Goes _ (pr v) (upto (pr v) _ _) _ _ _ ∧ Free (pr v) (upto (pr v) _ _) _ at g
  change Goes _ (pr v) (upto (pr v) _ _) _ _ _ ∧ Free (pr v) (upto (pr v) _ _) _
  rw [e]; exact g
/-- All symbols are in the table. -/
theorem table_of (g : going v i 0 h p) (h2 : ¬ i < xs.len) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (q : kept d0 d) (q' : kept d0 v) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) :
    p = 0 ∧ v.decTable.data.size = 2 ^ v.actualTableLog.toNat ∧ ∀ k, k < 2 ^ v.actualTableLog.toNat → (v.decTable.data[k]!).symbol.toNat = symbol (2 ^ v.actualTableLog.toNat) (pr v) k := by
  have sz : v.decTable.data.size = 2 ^ v.actualTableLog.toNat := by obtain ⟨⟨_, g⟩, -⟩ := g; simpa using g.size
  have a := all_of h2 hv ls q q' h0 h1
  unfold going at g; rw [a] at g
  obtain ⟨a1, a2⟩ := Goes.all (c := pr v) (valid_kept hv q').2.2 g.1 g.2
  exact ⟨UInt32.toNat_inj.1 a1, sz, fun k hk => by rw [← get_sym (by omega)]; exact a2 k hk⟩

/-! ### The table -/
variable {u : Int64}
theorem built.at (g : built v nx u) : v.decTable.data.size = 2 ^ v.actualTableLog.toNat ∧ nx.data.size = 256 ∧ (∀ k, k < v.symbolLen.toNat → (nx.data[k]!).toNat = num v.actualTableLog.toNat (pr v) u.toInt.toNat k) ∧
    (∀ k, k < 2 ^ v.actualTableLog.toNat → (v.decTable.data[k]!).symbol.toNat = symbol (2 ^ v.actualTableLog.toNat) (pr v) k) ∧
    ∀ k, k < u.toInt.toNat → (⟨(v.decTable.data[k]!).symbol.toNat, (v.decTable.data[k]!).nbBits.toNat, (v.decTable.data[k]!).newState.toNat⟩ : Cell) = cell v.actualTableLog.toNat (pr v) k := g
theorem built_start {ys : Slice Int16} {d' w : Scratch} {j : Int64} (g : going v i 0 h 0) (c : counts w nx j) (h2 : ¬ i < xs.len) (h3 : ¬ j < ys.len) (hv : valid d0) (ls : (xs.data.size : Int) = d.symbolLen.toNat) (ls' : (ys.data.size : Int) = d'.symbolLen.toNat)
    (q : kept d0 d) (qd : kept d0 d') (q' : kept d0 v) (qw : kept d0 w) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ Int64.toInt xs.len) (j0 : 0 ≤ j.toInt) (j1 : j.toInt ≤ Int64.toInt ys.len) : built v nx 0 := by
  obtain ⟨-, a1, a2⟩ := table_of g h2 hv ls q q' h0 h1
  have a := all_of h3 hv ls' qd qw j0 j1
  have n := (valid_kept hv qw).nums; have e := qw.len; have e' := q'.len
  refine ⟨a1, c.pr.1, fun k hk => ?_, a2, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  rw [c.pr.2 k (by omega), qw.pr, ← q'.pr]; simp [Zstd.Fse.num]
/-- Cell `u`: its symbol, and its number, from which it has its bits and its base. -/
theorem at_u {n : Int64} (g : built v nx u) (hv : valid d0) (q' : kept d0 v) (h0 : 0 ≤ u.toInt) (hu : u < n) (hn : (v.decTable.data.size : Int) = n.toInt) :
    u.toInt.toNat < 2 ^ v.actualTableLog.toNat ∧ (conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat = symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat ∧ symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat < (pr v).length ∧
    (nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]!).toNat = num v.actualTableLog.toNat (pr v) u.toInt.toNat (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) ∧
    num v.actualTableLog.toNat (pr v) u.toInt.toNat (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) ≠ 0 ∧
    num v.actualTableLog.toNat (pr v) u.toInt.toNat (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) < 2 * 2 ^ v.actualTableLog.toNat ∧
    num v.actualTableLog.toNat (pr v) u.toInt.toNat (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) < 2 * cells ((pr v).getD (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) 0) := by
  have w := valid_kept hv q'
  have nn := w.nums
  obtain ⟨g1, g2, g3, g4, -⟩ := g.at
  rw [Int64.lt_iff_toInt_lt] at hu
  have lt : u.toInt.toNat < 2 ^ v.actualTableLog.toNat := by omega
  have ok := w.2.2.symbol_ok lt
  change symbol _ (pr v) _ < (pr v).length ∧ 1 ≤ cells ((pr v).getD _ 0) at ok
  have e : (conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat = symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat := by rw [conv8_i, Int.toNat_natCast]; exact g4 _ lt
  have b := before_mono (L := v.actualTableLog.toNat) (c := pr v) (i := symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) (show u.toInt.toNat + 1 ≤ 2 ^ v.actualTableLog.toNat from lt)
  have al : before v.actualTableLog.toNat (pr v) _ _ = cells ((pr v).getD _ 0) := w.2.2.all ok.1
  rw [before_succ, ite_eq_left rfl, al] at b
  have le : cells ((pr v).getD _ 0) ≤ _ := w.2.2.le (i := symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) ok.1
  have nm : num v.actualTableLog.toNat (pr v) u.toInt.toNat (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) = cells ((pr v).getD (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) 0) + before v.actualTableLog.toNat (pr v) u.toInt.toNat (symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat) := rfl
  exact ⟨lt, e, ok.1, by rw [e]; exact g3 _ (by omega), by omega, by omega, by omega⟩
/-- The bits and the state that Go computes for the cell with number `x`. -/
theorem lead_nat {x lg : UInt32} {n : UInt16} {w : Scratch} (hv : valid v) (hx : x = conv n) (lg_ : log2 x lg) (h0 : n.toNat ≠ 0) (h1 : n.toNat < 2 * 2 ^ v.actualTableLog.toNat) (hw : ts16 w = ts16 v) :
    (v.actualTableLog - conv lg).toNat = v.actualTableLog.toNat - n.toNat.log2 ∧
    ((if (v.actualTableLog - conv lg).toNat < 16 then n <<< UInt16.ofNat (v.actualTableLog - conv lg).toNat else 0) - ts16 w).toNat = n.toNat * 2 ^ (v.actualTableLog.toNat - n.toNat.log2) - 2 ^ v.actualTableLog.toNat ∧
    n.toNat * 2 ^ (v.actualTableLog.toNat - n.toNat.log2) - 2 ^ v.actualTableLog.toNat < 2 ^ v.actualTableLog.toNat := by
  have nn := hv.nums
  obtain ⟨l1, l2, l3⟩ := lead (L := v.actualTableLog.toNat) h0 h1
  have lg_ : lg.toNat = Nat.log2 x.toNat := lg_
  have xn : x.toNat = n.toNat := by rw [hx]; have := n.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
  rw [xn] at lg_
  have e : (v.actualTableLog - conv lg).toNat = v.actualTableLog.toNat - n.toNat.log2 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, conv32_8]; omega), conv32_8, lg_]; omega
  refine ⟨e, ?_, by omega⟩
  have sh : (if (v.actualTableLog - conv lg).toNat < 16 then n <<< UInt16.ofNat (v.actualTableLog - conv lg).toNat else 0).toNat = n.toNat * 2 ^ (v.actualTableLog.toNat - n.toNat.log2) := by
    rw [ite_eq_left (by omega), UInt16.toNat_shiftLeft, UInt16.toNat_ofNat', Nat.shiftLeft_eq, e, Nat.mod_eq_of_lt (a := v.actualTableLog.toNat - _) (by omega), Nat.mod_eq_of_lt (a := v.actualTableLog.toNat - _) (by omega), Nat.mod_eq_of_lt (by omega)]
  have tn := ts16_nat hv
  rw [hw, UInt16.toNat_sub_of_le _ _ (by rw [UInt16.le_iff_toNat_le, sh, tn]; exact l2), sh, tn]
theorem ts16_kept {w : Scratch} (q : kept d0 v) (q' : kept d0 w) : ts16 w = ts16 v := by unfold ts16; rw [q.2.1, q'.2.1]
/-- What Go puts in cell `u`. -/
theorem cell_at {n : Int64} {lg : UInt32} {w : Scratch} (g : built v nx u) (lg_ : log2 (conv nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]!) lg) (hv : valid d0) (q' : kept d0 v) (qw : kept d0 w) (h0 : 0 ≤ u.toInt) (hu : u < n)
    (hn : (v.decTable.data.size : Int) = n.toInt) :
    (v.actualTableLog - conv lg).toNat = (cell v.actualTableLog.toNat (pr v) u.toInt.toNat).bits ∧
    ((if (v.actualTableLog - conv lg).toNat < 16 then nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! <<< UInt16.ofNat (v.actualTableLog - conv lg).toNat else 0) - ts16 w).toNat = (cell v.actualTableLog.toNat (pr v) u.toInt.toNat).base ∧
    (cell v.actualTableLog.toNat (pr v) u.toInt.toNat).base < 2 ^ v.actualTableLog.toNat := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := at_u g hv q' h0 hu hn
  obtain ⟨b1, b2, b3⟩ := lead_nat (valid_kept hv q') rfl lg_ (by rw [a4]; exact a5) (by rw [a4]; exact a6) (ts16_kept q' qw)
  rw [a4] at b1 b2 b3
  rw [cell_num]
  exact ⟨b1, b2, b3⟩
/-- Go's first check never fails. -/
theorem no_state {n : Int64} {lg : UInt32} {w : Scratch} (c : ts16 w ≤ (if (v.actualTableLog - conv lg).toNat < 16 then nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! <<< UInt16.ofNat (v.actualTableLog - conv lg).toNat else 0) - ts16 w)
    (g : built v nx u) (lg_ : log2 (conv nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]!) lg) (hv : valid d0) (q' : kept d0 v) (qw : kept d0 w) (h0 : 0 ≤ u.toInt) (hu : u < n) (hn : (v.decTable.data.size : Int) = n.toInt) : False := by
  obtain ⟨-, a, b⟩ := cell_at g lg_ hv q' qw h0 hu hn
  rw [UInt16.le_iff_toNat_le, a, ts16_kept q' qw, ts16_nat (valid_kept hv q')] at c; omega
/-- The second only if one symbol has all cells. -/
theorem sole_of {n : Int64} {lg : UInt32} {w : Scratch} (c : (if (v.actualTableLog - conv lg).toNat < 16 then nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! <<< UInt16.ofNat (v.actualTableLog - conv lg).toNat else 0) - ts16 w = conv u)
    (z : v.actualTableLog - conv lg = 0) (g : built v nx u) (lg_ : log2 (conv nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]!) lg) (hv : valid d0) (q' : kept d0 v) (qw : kept d0 w) (h0 : 0 ≤ u.toInt) (hu : u < n)
    (hn : (v.decTable.data.size : Int) = n.toInt) : sole { v with decTable := t } := by
  obtain ⟨a1, a2, a3, -⟩ := at_u g hv q' h0 hu hn
  obtain ⟨b1, b2, b3⟩ := cell_at g lg_ hv q' qw h0 hu hn
  have w := valid_kept hv q'
  have := w.nums
  rw [z] at b1
  rw [c, convi_16 h0 (by omega)] at b2
  exact ⟨_, a3, alone_of w.2.2 a1 b1.symm b2.symm⟩
theorem built_next {n : Int64} {lg : UInt32} {w : Scratch} {t1 : Slice decSymbol} (g : built v nx u) (lg_ : log2 (conv nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]!) lg)
    (h1 : t1.data.size = v.decTable.data.size) (e1 : ∀ k : Nat, t1.data[k]! = if k = u.toInt.toNat then { newState := (v.decTable.data[u.toInt.toNat]!).newState, symbol := (v.decTable.data[u.toInt.toNat]!).symbol, nbBits := v.actualTableLog - conv lg } else v.decTable.data[k]!)
    (h2 : t.data.size = t1.data.size)
    (e2 : ∀ k : Nat, t.data[k]! = if k = u.toInt.toNat then { newState := (if (v.actualTableLog - conv lg).toNat < 16 then nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! <<< UInt16.ofNat (v.actualTableLog - conv lg).toNat else 0) - ts16 w, symbol := (t1.data[u.toInt.toNat]!).symbol, nbBits := (t1.data[u.toInt.toNat]!).nbBits } else t1.data[k]!)
    (h3 : nx'.data.size = nx.data.size)
    (e3 : ∀ k : Nat, nx'.data[k]! = if k = (conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat then nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! + 1 else nx.data[k]!)
    (hv : valid d0) (q' : kept d0 v) (qw : kept d0 w) (h0 : 0 ≤ u.toInt) (hu : u < n) (hn : (v.decTable.data.size : Int) = n.toInt) : built { v with decTable := t } nx' (u + 1) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := at_u g hv q' h0 hu hn
  obtain ⟨b1, b2, b3⟩ := cell_at g lg_ hv q' qw h0 hu hn
  obtain ⟨g1, g2, g3, g4, g5⟩ := g.at
  have nn := (valid_kept hv q').nums
  have nu : (u + 1).toInt.toNat = u.toInt.toNat + 1 := by rw [next_lt hu]; omega
  have t1u := e1 u.toInt.toNat
  rw [ite_eq_left rfl] at t1u
  have tk : ∀ k : Nat, k ≠ u.toInt.toNat → t.data[k]! = v.decTable.data[k]! := fun k hk => by rw [e2, ite_eq_right hk, e1, ite_eq_right hk]
  have tu := e2 u.toInt.toNat
  rw [ite_eq_left rfl, t1u] at tu
  have sym : ∀ k : Nat, (t.data[k]!).symbol = (v.decTable.data[k]!).symbol := fun k => by
    by_cases c : k = u.toInt.toNat
    · rw [c, tu]
    · rw [tk k c]
  refine ⟨h2.trans (h1.trans g1), h3.trans g2, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · change k < v.symbolLen.toNat at hk
    change _ = num v.actualTableLog.toNat (pr v) (u + 1).toInt.toNat k
    rw [nu, num_succ, e3, a2]
    by_cases c : k = symbol (2 ^ v.actualTableLog.toNat) (pr v) u.toInt.toNat
    · rw [ite_eq_left c, ite_eq_left c.symm, UInt16.toNat_add, ← a2, a4, c, show (1 : UInt16).toNat = 1 from rfl]; omega
    · rw [ite_eq_right c, ite_eq_right fun h => c h.symm, g3 k hk]; rfl
  · change ((t.data[k]!).symbol).toNat = _
    rw [sym]; exact g4 k hk
  · change (⟨((t.data[k]!).symbol).toNat, ((t.data[k]!).nbBits).toNat, ((t.data[k]!).newState).toNat⟩ : Cell) = cell v.actualTableLog.toNat (pr v) k
    rw [nu] at hk
    by_cases c : k = u.toInt.toNat
    · rw [c, tu]
      dsimp only
      rw [g4 _ a1, b2, b1]
      simp only [cell_num]
    · rw [tk k c]; exact g5 k (by omega)
theorem table_end {n : Int64} (g : built v nx u) (m : smalls v) (h2 : ¬ u < n) (hv : valid d0) (q' : kept d0 v) (hn : (v.decTable.data.size : Int) = n.toInt) : fsego.table v := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := g.at
  have w := valid_kept hv q'
  have nn := w.nums
  rw [Int64.lt_iff_toInt_lt] at h2
  refine ⟨g1, fun k hk => g5 k (by omega), fun hz k hk => ?_⟩
  change 0 < (cell v.actualTableLog.toNat (pr v) k).bits
  have ok := w.2.2.symbol_ok hk
  change symbol _ (pr v) _ < (pr v).length ∧ 1 ≤ cells ((pr v).getD _ 0) at ok
  have b := before_mono (L := v.actualTableLog.toNat) (c := pr v) (i := symbol (2 ^ v.actualTableLog.toNat) (pr v) k) (show k + 1 ≤ 2 ^ v.actualTableLog.toNat from hk)
  have al : before v.actualTableLog.toNat (pr v) _ _ = cells ((pr v).getD _ 0) := w.2.2.all ok.1
  rw [before_succ, ite_eq_left rfl, al] at b
  have s : 2 * (pr v).getD (symbol (2 ^ v.actualTableLog.toNat) (pr v) k) 0 < ((2 ^ v.actualTableLog.toNat : Nat) : Int) := by have := m hz (symbol (2 ^ v.actualTableLog.toNat) (pr v) k); simpa using this
  have c : 2 * cells ((pr v).getD (symbol (2 ^ v.actualTableLog.toNat) (pr v) k) 0) < 2 ^ v.actualTableLog.toNat := by unfold cells; split <;> omega
  have nm : num v.actualTableLog.toNat (pr v) k (symbol (2 ^ v.actualTableLog.toNat) (pr v) k) = cells ((pr v).getD (symbol (2 ^ v.actualTableLog.toNat) (pr v) k) 0) + before v.actualTableLog.toNat (pr v) k (symbol (2 ^ v.actualTableLog.toNat) (pr v) k) := rfl
  rw [cell_num]
  have := (Nat.log2_lt (n := num v.actualTableLog.toNat (pr v) k (symbol (2 ^ v.actualTableLog.toNat) (pr v) k)) (k := v.actualTableLog.toNat) (by omega)).2 (by omega)
  dsimp only; omega
/-- The table has the same size all along. -/
theorem same_len (g : built v nx u) (g' : going d i 0 h 0) (q' : kept d0 v) (q : kept d0 d) : (v.decTable.data.size : Int) = d.decTable.len.toInt := by
  have sz : d.decTable.data.size = 2 ^ d.actualTableLog.toNat := by obtain ⟨⟨_, g⟩, -⟩ := g'; simpa using g.size
  rw [g.at.1, len_int, sz, q.log, q'.log]
theorem shift_pos (hv : valid d) : 0 ≤ (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0).toInt := by
  have := hv.nums; rw [shift_int (by omega)]; exact Int.natCast_nonneg _
theorem byte_pos (x : UInt8) : 0 ≤ (conv x : Int64).toInt := by rw [conv8_i]; exact Int.natCast_nonneg _
theorem word_pos (x : UInt32) : 0 ≤ (conv x : Int64).toInt := by rw [conv32_i]; exact Int.natCast_nonneg _
/-- The argument of `highBits`. -/
theorem high_arg {n : Int64} (g : built v nx u) (hv : valid d0) (q' : kept d0 v) (h0 : 0 ≤ u.toInt) (hu : u < n) (hn : (v.decTable.data.size : Int) = n.toInt) :
    ¬ (((conv nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! : UInt32).toNat : Nat) : Int) = 0 ∧
    (((conv nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! : UInt32).toNat : Nat) : Int) < 65536 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := at_u g hv q' h0 hu hn
  have := (valid_kept hv q').nums
  rw [← a4] at a5 a6
  generalize nx.data[(conv (v.decTable.data[u.toInt.toNat]!).symbol : Int64).toInt.toNat]! = n at *
  have xn : (conv n : UInt32).toNat = n.toNat := by have := n.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
  rw [xn]; omega

/-! ### Bounds -/
theorem kept_refl : kept d d := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem norm_len (hv : valid d0) (q : kept d0 v) : (v.norm.data.size : Int) = 256 ∧ (v.symbolLen.toNat : Int) ≤ 256 := by have := (valid_kept hv q).nums; omega
theorem len_pos {α} [Inhabited α] (a : Slice α) : Int64.toInt 0 ≤ a.len.toInt := by rw [len_int]; exact Int.natCast_nonneg _
theorem idx_lt {α} [Inhabited α] {a : Slice α} (h : i < a.len) : i.toInt < (a.data.size : Int) := by rw [Int64.lt_iff_toInt_lt, len_int] at h; exact h
theorem idx_of {n : Int64} (h : i < n) (hn : (v.decTable.data.size : Int) = n.toInt) : i.toInt < (v.decTable.data.size : Int) := by rw [hn]; exact Int64.lt_iff_toInt_lt.1 h
theorem next_ok {n : Int64} (h : i < n) (h0 : 0 ≤ i.toInt) : 0 ≤ (i + 1).toInt ∧ (i + 1).toInt ≤ n.toInt ∧ (n.toInt - (i + 1).toInt).toNat < (n.toInt - i.toInt).toNat := by
  have := next_lt h
  rw [Int64.lt_iff_toInt_lt] at h; omega
theorem next_idx (hi : i < xs.len) (h0 : 0 ≤ i.toInt) (hv : valid d0) (ls : (xs.data.size : Int) = d0.symbolLen.toNat) (hn : (nx.data.size : Int) = 256) : i.toInt < (nx.data.size : Int) := by
  have := idx_lt hi; have := hv.nums; omega
theorem byte_idx (x : UInt8) (hn : (nx.data.size : Int) = 256) : (conv x : Int64).toInt < (nx.data.size : Int) := by rw [hn]; exact byte_lt x
theorem built_len (g : built v nx i) : (nx.data.size : Int) = 256 := by have := g.at.2.1; omega
theorem same_256 (h : nx'.data.size = nx.data.size) (hn : (nx.data.size : Int) = 256) : (nx'.data.size : Int) = 256 := by rw [h]; exact hn
theorem smalls_table (m : smalls v) : smalls { v with decTable := t } := m
theorem size_256 (h : (nx.data.size : Int) = Int64.toInt 256) : (nx.data.size : Int) = 256 := h
theorem at_none {α : Type} {P : Prop} (h : (none : Option α) = none → P) : P := h rfl
theorem idx_same {n : Int64} (h : i < n) (e : t.data.size = v.decTable.data.size) (hn : (v.decTable.data.size : Int) = n.toInt) : i.toInt < (t.data.size : Int) := by rw [e]; exact idx_of h hn
end fsego
