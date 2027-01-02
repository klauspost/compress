import packgo.packgo_gen
import encgo.close
import Bridge.PackFacts
/-! huff0's `compress`: a `Scratch` as lists, and the small functions. -/
open Go2Lean Std.WP Bridge Zstd.Written
namespace packgo
/-- The bytes of a slice. -/
abbrev B (s : Slice UInt8) : List Nat := s.data.toList.map (·.toNat)
abbrev tab (t : Slice cTableEntry) (l : UInt8) : Tab := ⟨t.data.toList.map (·.nBits.toNat), t.data.toList.map (·.val.toNat), l.toNat⟩
/-- A `Scratch` as lists. The contracts have this written out. -/
abbrev view (d : Scratch) : Pk := ⟨policy d.Reuse.toNat, d.TableLog.toNat, d.srcLen.toInt.toNat, d.count.data.toList.map (·.toNat), d.symbolLen.toNat, tab d.cTable d.actualTableLog,
  tab d.prevTable d.prevTableLog, tab d.oldTable d.oldTableLog, d.canRestore, d.clearCount, d.maxCount.toInt.natAbs, B d.Out, B d.OutTable⟩
variable {d e v s a : Scratch} {src : Slice UInt8} {i : Int64} {m m' : UInt32} {use use' : Bool} {c : Slice UInt32}

theorem B_len {s : Slice UInt8} : (B s).length = s.data.size := by simp [B]
theorem below {s : Slice UInt8} : ∀ x ∈ B s, x < 256 := by
  intro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.toNat_lt
theorem c_len {s : Slice UInt32} : (s.data.toList.map (·.toNat)).length = s.data.size := by simp
theorem c_at {s : Slice UInt32} {k : Nat} (h : k < s.data.size) : (s.data.toList.map (·.toNat)).getD k 0 = (s.data[k]!).toNat := by simp [List.getD_eq_getElem?_getD, h]
theorem c_out {s : Slice UInt32} {k : Nat} (h : s.data.size ≤ k) : (s.data.toList.map (·.toNat)).getD k 0 = 0 := by simp [List.getD_eq_getElem?_getD, h]

theorem b_at {s : Slice UInt8} {k : Nat} (h : k < s.data.size) : (B s)[k]? = some (s.data[k]!).toNat := by simp [h]
theorem n_at {s : Slice cTableEntry} {k : Nat} (h : k < s.data.size) : (s.data.toList.map (·.nBits.toNat)).getD k 0 = (s.data[k]!).nBits.toNat := by simp [List.getD_eq_getElem?_getD, h]

theorem zero_len {α} [Inhabited α] {s : Slice α} : Int64.toInt 0 ≤ Int64.toInt s.len := by rw [len_int]; exact Int.natCast_nonneg _

theorem lt_size {α} [Inhabited α] {s : Slice α} {i : Int64} (h : ¬ s.len ≤ i) : i.toInt < s.data.size := by rw [Int64.le_iff_toInt_le, len_int] at h; omega
theorem lt_size' {α} [Inhabited α] {s : Slice α} {i : Int64} (h : i < s.len) : i.toInt < s.data.size := by rwa [Int64.lt_iff_toInt_lt, len_int] at h
theorem conv8_ge {x : UInt8} : 0 ≤ (conv x : Int64).toInt := by rw [conv8_i]; exact Int.natCast_nonneg _

/-! ### Counting -/
theorem counting_start (h : begun s src) : counting s s src 0 := by
  have h : (view s).Begun (B src) := h
  refine ⟨rfl, ?_⟩
  show Tally (view s).counts ((B src).take 0)
  rw [h.counts, List.take_zero]; exact .start
theorem counting_next (g : begun s src) (h : counting s v src i) (hs : c.data.size = v.count.data.size) (hi : i < src.len) (h0 : 0 ≤ i.toInt)
    (hc : ∀ k : Nat, c.data[k]! = if k = (conv src.data[i.toInt.toNat]! : Int64).toInt.toNat then v.count.data[(conv src.data[i.toInt.toNat]! : Int64).toInt.toNat]! + 1 else v.count.data[k]!) :
    counting s { v with count := c } src (i + 1) := by
  obtain ⟨h1, h2⟩ := h
  have h2 : Tally (view v).counts ((B src).take i.toInt.toNat) := h2
  obtain ⟨u1, u2⟩ := encgo.up_int hi h0
  rw [len_int] at u2
  have big : (B src).length < 2 ^ 18 := (show (view s).Begun (B src) from g).src.2.2
  have z : v.count.data.size = 256 := by rw [← h2.1, c_len]
  refine ⟨congrArg (fun x : Pk => { x with counts := (view { v with count := c }).counts }) h1, ?_⟩
  show Tally (c.data.toList.map (·.toNat)) ((B src).take (i + 1).toInt.toNat)
  have hj : i.toInt.toNat < src.data.size := by omega
  have q : (B src)[i.toInt.toNat]? = some (src.data[i.toInt.toNat]!).toNat := b_at hj
  rw [u1, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega, List.take_add_one, q]
  have b := (src.data[i.toInt.toNat]!).toNat_lt
  simp only [conv8_i, Int.toNat_natCast] at hc
  refine h2.next (by rw [c_len, hs, z]) fun k => ?_
  by_cases hk : k < 256
  · rw [c_at (by omega), hc]
    split
    · have := h2.2 (src.data[i.toInt.toNat]!).toNat
      have l1 := List.count_le_length (a := (src.data[i.toInt.toNat]!).toNat) (l := (B src).take i.toInt.toNat)
      have l2 := List.length_take_le i.toInt.toNat (B src)
      have l3 : ((B src).take i.toInt.toNat).length ≤ (B src).length := by rw [List.length_take]; exact Nat.min_le_right ..
      rw [c_at (by omega)] at this ⊢
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
    · rw [c_at (by omega)]
  · rw [ite_eq_right (by omega), c_out (by omega), c_out (by omega)]
theorem byte_in (h : counting s v src i) {x : UInt8} : (conv x : Int64).toInt < v.count.data.size := by
  have := h.2.1; rw [c_len] at this; rw [conv8_i, this]; have := x.toNat_lt; omega
/-- All bytes are counted. -/
theorem tally_all (h : counting s v src i) (hi : ¬ i < src.len) : Tally (view v).counts (B src) := by
  have h2 : Tally (view v).counts ((B src).take i.toInt.toNat) := h.2
  rwa [List.take_of_length_le] at h2
  rw [Int64.lt_iff_toInt_lt, len_int] at hi; rw [B_len]; omega

/-! ### The largest count, and the last symbol -/
theorem same_count (T : Tally (view a).counts (B src)) (T' : Tally (view v).counts (B src)) {k : Nat} (hk : k < a.count.data.size) : (view v).counts.getD k 0 = (a.count.data[k]!).toNat := by
  rw [T'.2, ← T.2]; exact c_at hk
theorem topping_start (h : counting s v src i) (hi : ¬ i < src.len) : topping s v src 0 0 use := by
  have h1 : view v = { view s with counts := (view v).counts } := h.1
  refine ⟨?_, tally_all h hi, ?_⟩
  · show view v = { view s with counts := (view v).counts, syms := (view v).syms }
    rw [h1]
  · show Topping (view v).counts (view v).prev.lens (view s).syms (view v).syms 0 0 use
    rw [show (view v).syms = (view s).syms by rw [h1]]; exact .start
variable {j : Int64}
theorem topping_zero (T : counting s a src j) (hj : ¬ j < src.len) (h : topping s v src i m use) (hi : i < a.count.len) (h0 : 0 ≤ i.toInt) (z : a.count.data[i.toInt.toNat]! = 0) :
    topping s v src (i + 1) m use := by
  obtain ⟨u1, u2⟩ := encgo.up_int hi h0
  rw [len_int] at u2
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rw [u1, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]
  refine h3.zero ?_
  rw [same_count (v := v) (tally_all T hj) h2 (by omega), z]; rfl
theorem topping_used (T : counting s a src j) (hj : ¬ j < src.len) (h : topping s v src i m use) (hi : i < a.count.len) (h0 : 0 ≤ i.toInt) (z : ¬ a.count.data[i.toInt.toNat]! = 0)
    (e : m' = if m < a.count.data[i.toInt.toNat]! then a.count.data[i.toInt.toNat]! else m) (u : use' = true → use = true ∧ ¬ v.prevTable.len ≤ i ∧ ¬ (v.prevTable.data[i.toInt.toNat]!).nBits = 0) :
    topping s { v with symbolLen := conv i + 1 } src (i + 1) m' use' := by
  obtain ⟨u1, u2⟩ := encgo.up_int hi h0
  rw [len_int] at u2
  obtain ⟨h1, h2, h3⟩ := h
  have h2 : Tally (view v).counts (B src) := h2
  have sz : a.count.data.size = 256 := by rw [← (tally_all T hj).1, c_len]
  have at' := same_count (v := v) (tally_all T hj) h2 (k := i.toInt.toNat) (by omega)
  have n : (conv i + 1 : UInt16).toNat = i.toInt.toNat + 1 := by
    rw [UInt16.toNat_add, convi_16 h0 (by omega)]; show (_ + 1) % 65536 = _; omega
  refine ⟨?_, h2, ?_⟩
  · exact congrArg (fun x : Pk => { x with syms := (conv i + 1 : UInt16).toNat }) h1
  · rw [u1, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]
    show Topping (view v).counts (view v).prev.lens (view s).syms (conv i + 1 : UInt16).toNat _ _ _
    rw [n]
    refine Topping.used h3 (fun q => z (UInt32.toNat_inj.1 (at' ▸ q))) ?_ fun x => ?_
    · show m'.toNat = max m.toNat ((view v).counts.getD i.toInt.toNat 0)
      rw [at', e]; split <;> (rename_i q; rw [UInt32.lt_iff_toNat_lt] at q; omega)
    · obtain ⟨x1, x2, x3⟩ := u x
      rw [Int64.le_iff_toInt_le, len_int] at x2
      have w : i.toInt.toNat < v.prevTable.data.size := by omega
      refine ⟨x1, by show _ < (List.map _ _).length; simpa using w, ?_⟩
      show (List.map _ _).getD _ 0 ≠ 0
      rw [n_at w]
      exact fun q => x3 (UInt8.toNat_inj.1 q)
theorem counted_of (T : counting s a src j) (hj : ¬ j < src.len) (h : topping s v src i m use) (hi : ¬ i < a.count.len) (g : begun s src) (p : use = true → 0 < a.prevTable.len) :
    counted s v src (conv m) use := by
  have g : (view s).Begun (B src) := g
  obtain ⟨h1, h2, t1, t2, t3, t4⟩ := h
  have h1 : view v = { view s with counts := (view v).counts, syms := (view v).syms } := h1
  have h2 : Tally (view v).counts (B src) := h2
  have sz : a.count.data.size = 256 := by rw [← (tally_all T hj).1, c_len]
  rw [Int64.lt_iff_toInt_lt, len_int] at hi
  have hi : 256 ≤ i.toInt.toNat := by omega
  have out (k : Nat) (hk : 256 ≤ k) : (view v).counts.getD k 0 = 0 := by rw [h2.2]; exact List.count_eq_zero.2 fun q => absurd (below k q) (by omega)
  have some' : ¬ ∀ k, k < i.toInt.toNat → (view v).counts.getD k 0 = 0 := by
    intro q
    obtain ⟨x, l, e⟩ : ∃ x l, B src = x :: l := by
      have := g.src.2.1
      cases h : B src with
      | nil => rw [h] at this; exact absurd this (by decide)
      | cons x l => exact ⟨x, l, rfl⟩
    have := q x (by have := below x (by rw [e]; exact List.mem_cons_self); omega)
    rw [h2.2, e, List.count_cons_self] at this; omega
  have t3 := (ite_eq_right some').symm ▸ t3
  have b (k : Nat) : (view v).counts.getD k 0 ≤ m.toNat := if q : k < i.toInt.toNat then t1 k q else by rw [out k (by omega)]; exact Nat.zero_le _
  have cm : (conv m : Int64).toInt = m.toNat := conv32_i m
  have last : Last (view v).counts (view v).syms := by
    obtain ⟨x1, x2, x3, x4⟩ := t3
    refine ⟨x1, Classical.byContradiction fun q => x3 (out _ (Nat.le_sub_one_of_lt (Nat.lt_of_not_le q))), x3, fun k hk => if q : k < i.toInt.toNat then x4 k hk q else out k (by omega)⟩
  refine ⟨by rw [cm]; omega, h1, h2, last, ?_, ?_, fun u => ?_⟩
  · intro k; rw [cm, Int.toNat_natCast]; exact b k
  · rw [cm, Int.toNat_natCast]
    obtain z | ⟨k, -, e⟩ := t2
    · exact absurd (fun k _ => Nat.le_zero.1 (z ▸ b k)) some'
    · exact ⟨k, e⟩
  · refine ⟨fun e => ?_, known_of h2 (fun k hk n => t4 u k (by omega) n) below⟩
    have p := p u
    have q : (view v).prev.lens = (view a).prev.lens := by rw [h1, show view a = { view s with counts := (view a).counts } from T.1]
    have e : (view a).prev.lens = [] := q ▸ e
    rw [Int64.lt_iff_toInt_lt, len_int] at p
    have e : (a.prevTable.data.toList.map (·.nBits.toNat)).length = 0 := congrArg List.length e
    simp at e; rw [e] at p; exact absurd p (by decide)

/-! ### The limit for the length of the codes -/
theorem two.nums (h : two s src) : 2 ≤ s.srcLen.toInt.toNat ∧ s.srcLen.toInt.toNat = (B src).length ∧ s.srcLen.toInt.toNat < 2 ^ 18 ∧ 2 ≤ s.symbolLen.toNat ∧ s.symbolLen.toNat ≤ 256 ∧ 5 ≤ s.TableLog.toNat ∧ s.TableLog.toNat ≤ 11 := by
  have h : (view s).Two (B src) := h
  have h3 : (view s).src = s.srcLen.toInt.toNat := rfl
  have h4 : (view s).syms = s.symbolLen.toNat := rfl
  have h5 : (view s).log = s.TableLog.toNat := rfl
  have u := used_len h.tally h.last below
  have v : 2 ≤ usedTo (view s).counts (view s).syms := used_two h.last h.two
  have w : usedTo (view s).counts (view s).syms ≤ (view s).syms := used_syms
  have := h.src; have := h.log; have := h.last.2.1
  omega
theorem two.tally256 (h : two s src) : (s.count.data.toList.map (·.toNat)).length = 256 := (show (view s).Two (B src) from h).tally.1
theorem src32 (h : two s src) : (conv s.srcLen : UInt32).toNat = (B src).length := by
  have := h.nums; have := s.srcLen.toInt_lt
  rw [show (conv s.srcLen : UInt32).toNat = s.srcLen.toInt.toNat by simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; generalize s.srcLen.toInt = z at *; simp; omega]; omega
theorem syms32 (h : two s src) : (conv (s.symbolLen - 1) : UInt32).toNat = s.symbolLen.toNat - 1 := by
  have := h.nums
  have e : (s.symbolLen - 1).toNat = s.symbolLen.toNat - 1 := by rw [UInt16.toNat_sub_of_le _ _ (by rw [UInt16.le_iff_toNat_le]; show 1 ≤ _; omega)]; rfl
  rw [show (conv (s.symbolLen - 1) : UInt32).toNat = (s.symbolLen - 1).toNat by have := (s.symbolLen - 1).toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega, e]
variable {x y : UInt32} {l : UInt8}
theorem log_lt {v n : UInt32} (h : isLog v n) {b : Nat} (z : v.toNat ≠ 0) (l : v.toNat < 2 ^ b) : n.toNat < b := by
  rw [show n.toNat = v.toNat.log2 from h]; exact (Nat.log2_lt z).2 l
theorem byte_of {n k : UInt32} (h : n.toNat + k.toNat < 256) : (conv (n + k) : UInt8).toNat = n.toNat + k.toNat := by
  have e : (n + k).toNat = n.toNat + k.toNat := by rw [UInt32.toNat_add]; omega
  rw [Bridge.conv32_8, e]; omega
theorem enough_a (h : two s src) (g : isLog (conv s.srcLen) x) : enough s (conv (x + 1)) := by
  have T : (view s).Two (B src) := h
  have n := h.nums; have e := src32 h
  have l : x.toNat < 18 := log_lt g (by omega) (by omega)
  have o : (1 : UInt32).toNat = 1 := rfl
  have b : (conv (x + 1) : UInt8).toNat = x.toNat + 1 := byte_of (by omega)
  refine ⟨by omega, ?_⟩
  rw [b, show x.toNat = (B src).length.log2 by rw [← e]; exact g]
  exact enough_src T.tally T.last below
theorem enough_b (h : two s src) (g : isLog (conv (s.symbolLen - 1)) y) : enough s (conv (y + 2)) := by
  have n := h.nums; have e := syms32 h
  have l : y.toNat < 8 := log_lt g (by omega) (by omega)
  have o : (2 : UInt32).toNat = 2 := rfl
  have b : (conv (y + 2) : UInt8).toNat = y.toNat + 2 := byte_of (by omega)
  refine ⟨by omega, ?_⟩
  rw [b, show y.toNat = (s.symbolLen.toNat - 1).log2 by rw [← e]; exact g]
  exact enough_syms
/-- A limit of at least that, or of 11, is high enough. -/
theorem limited_of {l b : UInt8} (h : two s src) (g : enough s b) (k : b ≤ l ∨ l = 11) (l1 : 1 ≤ l.toNat) (l2 : l.toNat ≤ 11) : limited s { s with actualTableLog := l } := by
  have T : (view s).Two (B src) := h
  refine ⟨rfl, l1, l2, ?_⟩
  obtain k | rfl := k
  · exact enough_more g.2 (UInt8.le_iff_toNat_le.1 k)
  · exact Nat.le_trans used_syms (Nat.le_trans T.last.2.1 (show 256 ≤ 2 ^ 11 by decide))
theorem conv32_of {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 2 ^ 32) : (conv x : UInt32).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; generalize x.toInt = z at *; simp; omega
theorem src_some (h : two s src) : (conv s.srcLen : UInt32).toNat ≠ 0 := by have := src32 h; have := h.nums; omega
theorem src1_some (h : two s src) : (conv (s.srcLen - 1) : UInt32).toNat ≠ 0 := by
  have n := h.nums; have := s.srcLen.toInt_lt
  have e : (s.srcLen - 1).toInt = s.srcLen.toInt - 1 := by
    rw [Int64.toInt_sub, show Int64.toInt 1 = 1 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [conv32_of (by omega) (by omega)]; omega
theorem syms_some (h : two s src) : (conv (s.symbolLen - 1) : UInt32).toNat ≠ 0 := by have := syms32 h; have := h.nums; omega

/-! ### Other tables -/
theorem two_limited (h : two s src) (g : limited s e) : two e src := by
  have h : (view s).Two (B src) := h
  have g : (view s).Limited (view e) := g
  show (view e).Two (B src)
  rw [g.1]; exact ⟨h.tally, h.last, h.two, h.src, h.log⟩
theorem enough_limited (g : limited s e) : enough e e.actualTableLog :=
  ⟨Nat.le_trans g.2.2.1 (by decide), g.2.2.2⟩
theorem built_limited (g : limited s e) (h : built e v src) : built s v src := by
  have g : (view s).Limited (view e) := g
  have h : (view e).Built (view v) (B src) := h
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (by rw [g.1])⟩
  show view v = { view s with cur := (view v).cur }
  rw [h.1, g.1]
theorem steady_log (g : steady s v) {l : UInt8} : steady s { v with actualTableLog := l } := by
  have g : view v = { view s with cur := (view v).cur } := g
  have e := congrArg (fun x : Pk => { x with cur := tab v.cTable l }) g
  exact e
theorem two_steady (h : two s src) (g : steady s v) : two v src := by
  have h : (view s).Two (B src) := h
  show (view v).Two (B src)
  rw [show view v = { view s with cur := (view v).cur } from g]; exact ⟨h.tally, h.last, h.two, h.src, h.log⟩
theorem steady_built (g : steady s v) {l : UInt8} (h : built { v with actualTableLog := l } e src) : steady s e := by
  have g : view { v with actualTableLog := l } = { view s with cur := tab v.cTable l } := steady_log g
  have h : view e = { view { v with actualTableLog := l } with cur := (view e).cur } := h.1
  show view e = { view s with cur := (view e).cur }
  rw [h, g]
theorem coded_built (h : built v e src) : coded e src := ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem sized_built (h : built v e src) : sized e := by
  have a := h.2.2.2.2; have b := congrArg Pk.syms h.1
  show e.cTable.data.size = (view e).syms
  rw [b]; exact (Array.length_toList.symm.trans (List.length_map _).symm).trans a
theorem enough_steady (h : enough s l) (g : steady s v) : enough v l := by
  refine ⟨h.1, ?_⟩
  show usedTo (view v).counts (view v).syms ≤ _
  rw [show view v = { view s with cur := (view v).cur } from g]; exact h.2
theorem enough_up {b l : UInt8} (h : enough s b) (k : b.toNat ≤ l.toNat) (z : l.toNat ≤ 11) : enough s l := ⟨Nat.le_trans z (by decide), enough_more h.2 k⟩
theorem limited_steady {l b : UInt8} (g : steady s v) (h : enough s b) (k : b.toNat ≤ l.toNat) (l1 : 1 ≤ l.toNat) (l2 : l.toNat ≤ 11) : limited s { v with actualTableLog := l } := by
  have g' := steady_log g (l := l)
  exact ⟨g', l1, l2, (enough_steady (enough_up h k l2) g').2⟩
/-- A new table has a code for the last symbol, so it is long enough. -/
theorem size_built (T : two e src) (h : coded e src) : e.symbolLen.toNat ≤ e.cTable.data.size := by
  have T : (view e).Two (B src) := T
  have k : Known (view e).cur.lens (B src) := h.2.2
  have z := T.last.2.2.1
  rw [T.tally.2] at z
  have := (k _ (List.count_pos_iff.1 (Nat.pos_of_ne_zero z))).1
  have l : (view e).cur.lens.length = e.cTable.data.size := by simp
  have : e.symbolLen.toNat - 1 < e.cTable.data.size := l ▸ this
  omega

/-! ### How many symbols are used -/
theorem max_nat (x y : UInt8) : (max x y).toNat = max x.toNat y.toNat := by
  show (if x ≤ y then y else x).toNat = _
  split <;> (rename_i h; rw [UInt8.le_iff_toNat_le] at h; omega)
theorem up8 {x : UInt8} (h : x.toNat ≤ 11) : (x + 1).toNat = x.toNat + 1 := by
  rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
variable {n : UInt32}
theorem spelled_next (h : spelled s i n) (b : begins s.count c) (hc : (c.data.size : Int) = s.symbolLen.toNat) (hs : s.symbolLen.toNat ≤ 256) (hi : i < c.len) (h0 : 0 ≤ i.toInt) {n' : UInt32}
    (e : n' = if 0 < c.data[i.toInt.toNat]! then n + 1 else n) (sz : s.count.data.size = 256) : spelled s (i + 1) n' := by
  have h : n.toNat = usedTo (view s).counts i.toInt.toNat := h
  obtain ⟨u1, u2⟩ := encgo.up_int hi h0
  rw [len_int] at u2
  have hj : i.toInt.toNat < c.data.size := by omega
  have v : (view s).counts.getD i.toInt.toNat 0 = (c.data[i.toInt.toNat]!).toNat := by rw [b _ hj]; exact c_at (by omega)
  have l : usedTo (view s).counts i.toInt.toNat ≤ i.toInt.toNat := used_syms
  show n'.toNat = usedTo (view s).counts (i + 1).toInt.toNat
  rw [u1, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]
  simp only [usedTo, upto]
  rw [show upto (fun j => if (view s).counts.getD j 0 = 0 then 0 else 1) i.toInt.toNat = n.toNat from h.symm, v, e]
  simp only [UInt32.lt_iff_toNat_lt, show (0 : UInt32).toNat = 0 from rfl]
  split
  · rw [ite_eq_right (by omega), UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
  · rw [ite_eq_left (by omega)]; rfl
/-- After the loop, `nonZero` is how many symbols are used. -/
theorem spelled_all (h : spelled s i n) (T : two s src) (hc : (c.data.size : Int) = s.symbolLen.toNat) (hi : ¬ i < c.len) (hl : i.toInt ≤ c.len.toInt) :
    n.toNat = usedTo (view s).counts (view s).syms ∧ 2 ≤ n.toNat ∧ n.toNat ≤ 256 := by
  have h : n.toNat = usedTo (view s).counts i.toInt.toNat := h
  have T' : (view s).Two (B src) := T
  rw [Int64.lt_iff_toInt_lt, len_int] at hi; rw [len_int] at hl
  have e : i.toInt.toNat = (view s).syms := by show _ = s.symbolLen.toNat; omega
  rw [e] at h
  have := T.nums
  have l : usedTo (view s).counts (view s).syms ≤ s.symbolLen.toNat := used_syms
  exact ⟨h, h ▸ used_two T'.last T'.two, by omega⟩
theorem log_some (h : spelled s i n) (T : two s src) (hc : (c.data.size : Int) = s.symbolLen.toNat) (hi : ¬ i < c.len) (hl : i.toInt ≤ c.len.toInt) : ¬ (n.toNat : Int) = 0 := by
  have := spelled_all h T hc hi hl; omega
theorem low_log (h : spelled s i n) (T : two s src) (hc : (c.data.size : Int) = s.symbolLen.toNat) (hi : ¬ i < c.len) (hl : i.toInt ≤ c.len.toInt) (g : isLog n x) :
    two s src ∧ 1 ≤ (conv (x + 1) : UInt8).toNat ∧ enough s (conv (x + 1)) ∧ (conv (x + 1) : UInt8).toNat ≤ (max s.TableLog (conv (x + 1))).toNat ∧ (max s.TableLog (conv (x + 1))).toNat ≤ 11 := by
  obtain ⟨u, u1, u2⟩ := spelled_all h T hc hi hl
  have l : x.toNat < 9 := log_lt g (by omega) (by omega)
  have o : (1 : UInt32).toNat = 1 := rfl
  have b : (conv (x + 1) : UInt8).toNat = x.toNat + 1 := byte_of (by omega)
  have := T.nums
  rw [max_nat]
  refine ⟨T, by omega, ⟨by omega, ?_⟩, by omega, by omega⟩
  rw [b, show x.toNat = n.toNat.log2 from g]
  exact u ▸ Nat.le_of_lt Nat.lt_log2_self

/-! ### Streams for the table that the decoder has -/
theorem reuse_coded {o : Slice UInt8} (h : usable s src) : coded { s with Out := o, actualTableLog := s.prevTableLog, cTable := s.prevTable } src := h
variable {o o' x : Slice UInt8}
theorem wrote_back (h : wrote { s with Out := o, actualTableLog := s.prevTableLog, cTable := s.prevTable } v) :
    wrote s { v with Out := o', OutData := x, actualTableLog := s.actualTableLog, cTable := s.cTable } := by
  have h : view v = { view s with cur := (view s).prev, out := (view v).out } := h
  exact congrArg (fun p : Pk => { p with cur := (view s).cur, out := B o' }) h
theorem laid_of {four : Bool} (h : wrote { s with Out := o, actualTableLog := s.prevTableLog, cTable := s.prevTable } v) {r : Option Err} (g : r = none → streams four v o src o') (n : ¬ r.isSome = true) (z : (o.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) :
    laid four { v with Out := o', OutData := x, actualTableLog := s.actualTableLog, cTable := s.cTable } src o' := by
  have h : view v = { view s with cur := (view s).prev, out := (view v).out } := h
  have g : Streams four (B o) (B o') (B src) (view v).cur.lens (view v).cur.L := g (Option.not_isSome_iff_eq_none.1 n)
  have z : o.data.size = 0 := by rw [Int.sub_self] at z; exact Int.ofNat_inj.1 z
  show Streams four [] (B o') (B src) (view v).prev.lens (view v).prev.L
  rw [List.length_eq_zero_iff.1 (B_len.trans z), h] at g
  rw [h]; exact g
theorem incompressible : ErrIncompressible = none ∨ Err.isSentinel ErrIncompressible "github.com/klauspost/compress/proofs/go/packgo.ErrIncompressible" = true := .inr rfl

/-! ### The start of a call -/
theorem clearing_start {l : UInt8} (r : ready s) (h5 : 5 ≤ l.toNat) (h11 : l.toNat ≤ 11) : clearing s { s with TableLog := l } 0 :=
  ⟨rfl, (show (view s).Ready from r).2, h5, h11, fun k h => absurd h (Nat.not_lt_zero k)⟩
theorem clearing_next (h : clearing s v i) (hi : i < s.count.len) (h0 : 0 ≤ i.toInt) (hs : c.data.size = v.count.data.size)
    (hc : ∀ k : Nat, c.data[k]! = if k = i.toInt.toNat then 0 else v.count.data[k]!) : clearing s { v with count := c } (i + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨u1, -⟩ := encgo.up_int hi h0
  have h2 : (view v).counts.length = 256 := h2
  refine ⟨congrArg (fun x : Pk => { x with counts := (view { v with count := c }).counts }) h1, by show (view { v with count := c }).counts.length = 256; rw [c_len, hs, ← h2, c_len], h3, h4, fun k hk => ?_⟩
  rw [u1, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega] at hk
  show (c.data.toList.map (·.toNat)).getD k 0 = 0
  by_cases a : k < c.data.size
  · rw [c_at a, hc]
    split
    · rfl
    · rw [← c_at (by omega)]; exact h5 k (by omega)
  · exact c_out (by omega)
theorem prepared_of {b : Bool} (r : ready s) (nr : ¬ s.canRestore = true) (E : view v = { view s with counts := (view v).counts, log := (view v).log }) (z : ∀ k, (view v).counts.getD k 0 = 0)
    (n : (view v).counts.length = 256) (h5 : 5 ≤ v.TableLog.toNat) (h11 : v.TableLog.toNat ≤ 11) (hl : ¬ 262143 < src.len) (h0 : 0 < (src.data.size : Int)) :
    prepared s { v with srcLen := src.len, clearCount := b, Out := default, OutTable := default, OutData := default } src := by
  have r : (view s).Ready := r
  rw [Int64.lt_iff_toInt_lt, len_int, show Int64.toInt 262143 = 262143 from rfl] at hl
  have l : (src.len.toInt).toNat = (B src).length := by rw [len_int, B_len]; rfl
  have g {α} (f : Pk → α) : f (view v) = f { view s with counts := (view v).counts, log := (view v).log } := congrArg f E
  have q : (B src).length = src.data.size := B_len
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, ⟨h5, h11⟩, l, by rw [q]; omega, by rw [q]; omega⟩, g Pk.reuse, g Pk.prev, g Pk.old⟩
  · show (view v).prev.Ok; rw [g Pk.prev]; exact r.1.prev
  · show (view v).counts = _
    refine List.eq_replicate_iff.2 ⟨n, fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := z k; rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at this
  · show (view v).most = 0; rw [g Pk.most]; exact r.1.most
  · show (view v).restore = false; rw [g Pk.restore]; exact Bool.eq_false_iff.2 nr
theorem prepared_cleared (r : ready s) (nr : ¬ s.canRestore = true) (h : clearing s v i) (hi : ¬ i < s.count.len) (hl : ¬ 262143 < src.len) (h0 : 0 < (src.data.size : Int)) :
    prepared s { v with srcLen := src.len, clearCount := false, Out := default, OutTable := default, OutData := default } src := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have z : (view s).counts.length = 256 := (show (view s).Ready from r).2
  rw [c_len] at z
  rw [Int64.lt_iff_toInt_lt, len_int] at hi
  have h2 : (view v).counts.length = 256 := h2
  refine prepared_of r nr h1 (fun k => ?_) h2 h3 h4 hl h0
  by_cases a : k < i.toInt.toNat
  · exact h5 k a
  · exact c_out (by rw [c_len] at h2; omega)
theorem prepared_clean {l : UInt8} (r : ready s) (nr : ¬ s.canRestore = true) (h : ¬ s.clearCount = true ∨ ¬ decide (s.maxCount = 0) = true) (h5 : 5 ≤ l.toNat) (h11 : l.toNat ≤ 11)
    (hl : ¬ 262143 < src.len) (h0 : 0 < (src.data.size : Int)) :
    prepared s { s with TableLog := l, srcLen := src.len, Out := default, OutTable := default, OutData := default } src := by
  have r' : (view s).Ready := r
  have m : s.maxCount.toInt.natAbs = 0 := r'.1.most
  have m : s.maxCount = 0 := Int64.toInt_inj.1 (by rw [Int.natAbs_eq_zero.1 m]; rfl)
  have c : ∀ x ∈ (view s).counts, x = 0 := r'.1.clean.resolve_left (h.resolve_right (fun q => q (decide_eq_true m)))
  refine prepared_of (v := { s with TableLog := l }) r nr rfl (fun k => ?_) r'.2 h5 h11 hl h0
  rw [List.getD_eq_getElem?_getD]
  cases e : (view s).counts[k]? with
  | none => rfl
  | some x => exact c x (List.mem_of_getElem? e)
theorem clear_in (r : ready s) (h : clearing s v i) (hi : i < s.count.len) : i.toInt < v.count.data.size := by
  have a : (view s).counts.length = 256 := (show (view s).Ready from r).2
  have b : (view v).counts.length = 256 := h.2.1
  rw [c_len] at a b
  have := lt_size' hi
  omega
theorem less_len {n : Int64} {k : Nat} (h : (n.toInt - i.toInt).toNat = k) (hi : i < n) (h0 : 0 ≤ i.toInt) : (n.toInt - (i + 1).toInt).toNat < k := by
  obtain ⟨u1, u2⟩ := encgo.up_int hi h0; omega
theorem log_in {l : UInt8} (h : ¬ 11 < l) (g : ¬ decide (l < 5) = true) : 5 ≤ l.toNat ∧ l.toNat ≤ 11 := by
  rw [decide_eq_true_eq] at g
  rw [UInt8.lt_iff_toNat_lt] at g h
  exact ⟨Nat.le_of_not_lt g, Nat.le_of_not_lt h⟩
theorem log_out {l : UInt8} (z : ¬ l = 0) (h : 11 < l ∨ decide (l < 5) = true) : ¬ (l.toNat : Int) = 0 ∧ ((l.toNat : Int) < 5 ∨ 11 < (l.toNat : Int)) := by
  rw [decide_eq_true_eq, UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt] at h
  exact ⟨fun e => z (UInt8.toNat_inj.1 (Int.ofNat_inj.1 e)), h.elim (fun h => .inr (Int.ofNat_lt.2 h)) fun h => .inl (Int.ofNat_lt.2 h)⟩
theorem too_long (h : 262143 < src.len) : 262143 < (src.data.size : Int) := by rwa [Int64.lt_iff_toInt_lt, len_int] at h
end packgo
