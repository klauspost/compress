import decgo.lemmasx
import Bridge.SyncFacts
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace decgo
open Zstd.Sync
theorem conv_int {x : UInt64} (h : (x.toNat : Int) < 9223372036854775808) : (conv x : Int64).toInt = x.toNat := by
  rw [conv_uint64_int64, Int.bmod_eq_of_le] <;> omega
theorem dict_ok {d : Slice UInt8} {w : Int64} (h : decide (d.len ≤ 9223372036854775807 - w) = true) (hw : 0 ≤ w.toInt) : (d.data.size : Int) ≤ 9223372036854775807 - w.toInt := by
  have h := Int64.le_iff_toInt_le.1 (of_decide_eq_true h); have := Int64.toInt_lt w
  rwa [len_int, Int64.toInt_sub, show Int64.toInt 9223372036854775807 = 9223372036854775807 from rfl, Int.bmod_eq_of_le (by omega) (by omega)] at h
theorem no_hist {h : Slice UInt8} (e : h.len = 0) : (h.data.size : Int) = 0 := by rw [← len_int, e]; rfl
/-- The size that a block may have. -/
abbrev mb (s : sequenceDecs) : Nat := min s.windowSize.toInt.toNat 131072
theorem mb_int {s : sequenceDecs} (h : 0 ≤ s.windowSize.toInt) : (min s.windowSize 131072).toInt = (min s.windowSize.toInt.toNat 131072 : Nat) := by
  rw [min_int, show Int64.toInt 131072 = 131072 from rfl]; omega
/-- What the numbers have to be, for nothing to overflow. -/
structure Fit (s : sequenceDecs) : Prop where
  out : (s.out.data.size : Int) ≤ s.outCap.toInt ∧ s.outCap.toInt < 35184372088832
  lit : (s.literals.data.size : Int) ≤ s.litCap.toInt ∧ s.litCap.toInt < 35184372088832
  limit : 0 ≤ s.outputLimit.toInt ∧ s.outputLimit.toInt < 2305843009213693952
  window : 0 ≤ s.windowSize.toInt
  sync : (s.maxSyncLen.toNat : Int) < 9223372036854775808
variable {s : sequenceDecs} {r : Int64}
theorem some_sync {x : UInt64} (h : ¬ x = 0) : 0 < x := by
  rw [UInt64.lt_iff_toNat_lt]; exact Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.1 e)
theorem room_min (h1 : (s.out.data.size : Int) ≤ s.outCap.toInt) (h2 : s.outCap.toInt < 35184372088832) (h3 : 0 ≤ s.outputLimit.toInt) (h4 : s.outputLimit.toInt < 2305843009213693952)
    (h : s.limitToCap = true) : room s (min s.outCap (s.out.len + s.outputLimit)) := by
  have := len_int s.out
  unfold room; rw [ite_eq_left h, min_int, add_ok (by omega), this]
theorem room_all (h : ¬ s.limitToCap = true) : room s s.outCap := by unfold room; rw [ite_eq_right h]
theorem room_le (f : Fit s) (h : room s r) : (s.out.data.size : Int) ≤ r.toInt ∧ r.toInt ≤ s.outCap.toInt := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := f
  unfold room at h; split at h <;> omega
theorem spare_of (f : Fit s) (h : room s r) (l : ¬ s.litCap < s.literals.len + 32) (h1 : s.maxSyncLen = 0 → ¬ r - s.out.len < min s.windowSize 131072 + 32)
    (h2 : ¬ s.maxSyncLen = 0 → ¬ r - s.out.len - 32 < min (conv s.maxSyncLen) (min s.windowSize 131072)) : spare s := by
  have rl := room_le f h
  obtain ⟨f1, f2, f3, f4, f5⟩ := f
  have ol := len_int s.out; have ll := len_int s.literals; have l32 := lits32
  have w := mb_int f4
  have e : r.toInt = _ := h
  rw [Int64.lt_iff_toInt_lt, add_ok (by omega)] at l
  refine ⟨by omega, ?_⟩
  rw [← e]
  by_cases z : s.maxSyncLen = 0
  · have := h1 z
    rw [Int64.lt_iff_toInt_lt, sub_ok (by omega), add_ok (by omega)] at this
    rw [ite_eq_left z]; omega
  · have := h2 z
    have b : (r - s.out.len).toInt = r.toInt - s.out.data.size := by rw [sub_ok (by omega)]; omega
    rw [Int64.lt_iff_toInt_lt, sub_ok (by omega), min_int, conv_int f5] at this
    rw [ite_eq_right z]; omega
/-! The block. -/
abbrev blk (s : sequenceDecs) (hist : Slice UInt8) : Block := (⟨if s.dict.data.size = 0 then (hist.data.toList.map (·.toNat)) else (s.dict.data.toList.map (·.toNat)), (s.out.data.toList.map (·.toNat)), (s.literals.data.toList.map (·.toNat)), s.nSeqs.toInt.toNat, s.windowSize.toInt.toNat + s.dict.data.size⟩ : Zstd.Sync.Block)
abbrev outs (t : sequenceDecs) (out : Slice UInt8) (ret pos lpos lr : Int64) : Zstd.Sync.Out := ⟨ret.toInt, (t.br.getD default).value.toNat, (t.br.getD default).cursor.toBitVec.toNat, (t.br.getD default).bitsRead.toNat, ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩, (out.data.toList.map (·.toNat)), pos.toInt, lpos.toInt, lr.toInt, t.seqSize.toInt⟩
/-- The most that it may make, and what `rejected` has. -/
abbrev lim (s : sequenceDecs) : Nat := (if s.limitToCap then min (min s.windowSize.toInt.toNat 131072) s.outputLimit.toInt.toNat else min s.windowSize.toInt.toNat 131072)
abbrev lims (s : sequenceDecs) : Nat := (if s.maxSyncLen = 0 then (if s.limitToCap then min (min s.windowSize.toInt.toNat 131072) s.outputLimit.toInt.toNat else min s.windowSize.toInt.toNat 131072) else min (if s.limitToCap then min (min s.windowSize.toInt.toNat 131072) s.outputLimit.toInt.toNat else min s.windowSize.toInt.toNat 131072) (min s.maxSyncLen.toNat (s.outCap.toInt - s.out.data.size).toNat))
theorem lims_le : lims s ≤ lim s := by unfold lims lim; split <;> omega
theorem lim_le : lim s ≤ min s.windowSize.toInt.toNat 131072 := by unfold lim; split <;> omega
/-- How `decodeSyncSimple` gets the room for the assembly from that for the block. -/
inductive Cap (s : sequenceDecs) (u : Bool) (r : Int64) : Int64 → Prop
  | all : Cap s u r r
  | safe : u = true → r - s.out.len > min s.windowSize 131072 → Cap s u r (s.out.len + min s.windowSize 131072)
  | slack : ¬ u = true → r - s.out.len > min s.windowSize 131072 + 32 → Cap s u r (s.out.len + (min s.windowSize 131072 + 32))
theorem roomy {u : Bool} {c : Int64} (f : Fit s) (h : room s r) (hu : ¬ u = true → spare s) (h0 : s.maxSyncLen = 0 → ¬ s.outCap - s.out.len < min s.windowSize 131072) (hc : Cap s u r c) :
    (s.out.data.size : Int) ≤ c.toInt ∧ c.toInt ≤ s.outCap.toInt ∧ s.out.data.size + lims s + (if u = true then 0 else 32) ≤ c.toInt.toNat := by
  have rl := room_le f h
  obtain ⟨f1, f2, f3, f4, f5⟩ := f
  have ol := len_int s.out; have l32 := lits32
  have w := mb_int f4
  have e : r.toInt = _ := h
  have o1 : (r - s.out.len).toInt = r.toInt - s.out.data.size := by rw [sub_ok (by omega)]; omega
  have o2 : (s.outCap - s.out.len).toInt = s.outCap.toInt - s.out.data.size := by rw [sub_ok (by omega)]; omega
  have o3 : (min s.windowSize 131072 + 32).toInt = (min s.windowSize.toInt.toNat 131072 : Nat) + 32 := by rw [add_ok (by omega)]; omega
  have o4 : (s.out.len + min s.windowSize 131072).toInt = s.out.data.size + (min s.windowSize.toInt.toNat 131072 : Nat) := by rw [add_ok (by omega)]; omega
  have o5 : (s.out.len + (min s.windowSize 131072 + 32)).toInt = s.out.data.size + ((min s.windowSize.toInt.toNat 131072 : Nat) + 32) := by rw [add_ok (by omega)]; omega
  have L := lims_le (s := s); have L2 := lim_le (s := s)
  cases hc with
  | all =>
    refine ⟨rl.1, rl.2, ?_⟩
    have z : s.maxSyncLen = 0 → (min s.windowSize.toInt.toNat 131072 : Nat) ≤ s.outCap.toInt - s.out.data.size := fun z => by have := h0 z; rw [Int64.lt_iff_toInt_lt] at this; omega
    cases u with
    | true =>
      rw [ite_eq_left rfl]
      by_cases y : s.maxSyncLen = 0
      · have := z y
        have : lim s ≤ r.toInt - s.out.data.size := by unfold lim; rw [e]; split <;> omega
        omega
      · have : lims s ≤ r.toInt - s.out.data.size := by unfold lims; rw [e, ite_eq_right y]; split <;> omega
        omega
    | false =>
      have hs : _ ∧ _ := hu (by decide)
      rw [ite_eq_right (by decide)]
      have hs := hs.2; rw [← e] at hs
      by_cases y : s.maxSyncLen = 0
      · rw [ite_eq_left y] at hs; omega
      · have : lims s ≤ min s.maxSyncLen.toNat (min s.windowSize.toInt.toNat 131072) := by
          have := L; have := L2
          have : lims s ≤ s.maxSyncLen.toNat := by unfold lims; rw [ite_eq_right y]; omega
          omega
        rw [ite_eq_right y] at hs; omega
  | safe a b => have b : _ < _ := Int64.lt_iff_toInt_lt.1 b; rw [o4, ite_eq_left a]; omega
  | slack a b => have b : _ < _ := Int64.lt_iff_toInt_lt.1 b; rw [o5, ite_eq_right a]; omega
/-- What comes before the output: the history, or a dictionary, which adds to the window. -/
inductive Before (s : sequenceDecs) (hist : Slice UInt8) : Slice UInt8 → Int64 → Prop
  | hist : ¬ s.dict.len > 0 → Before s hist hist s.windowSize
  | dict : s.dict.len > 0 → (s.dict.data.size : Int) ≤ 9223372036854775807 - s.windowSize.toInt → Before s hist s.dict (s.windowSize + s.dict.len)
variable {hist h1 o e lits : Slice UInt8} {win ret pos lpos lr c n : Int64} {u : Bool} {t t' : sequenceDecs}
theorem win_ok (f : 0 ≤ s.windowSize.toInt) (h : Before s hist h1 win) : 0 ≤ win.toInt := by
  cases h with
  | hist => exact f
  | dict a b => have := len_int s.dict; rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega
theorem Before.short (h : Before s hist h1 win) (a : (hist.data.size : Int) < 35184372088832) (b : (s.dict.data.size : Int) < 35184372088832) : (h1.data.size : Int) < 35184372088832 := by
  cases h with
  | hist => exact a
  | dict => exact b
theorem block_gives (h : syncs { s with seqSize := 0 } t h1 o win u ret pos lpos lr) (f : 0 ≤ s.windowSize.toInt) (b : Before s hist h1 win) :
    (blk s hist).Gives (inp s) o.data.size (if u = true then 0 else 32) (outs t o ret pos lpos lr) := by
  have dl := len_int s.dict; have z := lits32.2
  have h := h.1
  cases b with
  | hist a =>
    have a : ¬ _ < _ := fun x => a (Int64.lt_iff_toInt_lt.2 x)
    have e : s.dict.data.size = 0 := by omega
    have : blk s hist = (⟨hist.data.toList.map (·.toNat), s.out.data.toList.map (·.toNat), s.literals.data.toList.map (·.toNat), s.nSeqs.toInt.toNat, s.windowSize.toInt.toNat⟩ : Block) := by
      unfold blk; rw [ite_eq_left e, e]; rfl
    rw [this]; exact h
  | dict a b =>
    have a : _ < _ := Int64.lt_iff_toInt_lt.1 a
    have e : ¬ s.dict.data.size = 0 := by omega
    have w : (s.windowSize + s.dict.len).toInt = s.windowSize.toInt + s.dict.data.size := by rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega
    have : blk s hist = (⟨s.dict.data.toList.map (·.toNat), s.out.data.toList.map (·.toNat), s.literals.data.toList.map (·.toNat), s.nSeqs.toInt.toNat, (s.windowSize + s.dict.len).toInt.toNat⟩ : Block) := by
      unfold blk; rw [ite_eq_right e, w, Int.toNat_add f (by omega), Int.toNat_natCast]
    rw [this]; exact h
theorem sum3 (g : good s) (G : (blk s hist).Gives (inp s) o.data.size (if u = true then 0 else 32) (outs t o ret pos lpos lr)) (hn : s.nSeqs.toInt < 1099511627776)
    (hl : (s.literals.data.size : Int) < 1099511627776) (hr : ret = 0) (e : (blk s hist).result (inp s) ≠ none) : (t.seqSize + lr).toInt = t.seqSize.toInt + lr.toInt := by
  have := Block.Gives.sums g.1 G (by rw [hr]; rfl) e
  simp only [List.length_map, Array.length_toList] at this
  rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega
/-- The errors. -/
structure Ends (s : sequenceDecs) (hist : Slice UInt8) (t : sequenceDecs) (o : Slice UInt8) (ret pos lpos lr : Int64) : Prop where
  good : good s
  gives : ∃ sl, (blk s hist).Gives (inp s) o.data.size sl (outs t o ret pos lpos lr) ∧ s.out.data.size + lims s + sl ≤ o.data.size
  sums : ret = 0 → (blk s hist).result (inp s) ≠ none → (t.seqSize + lr).toInt = t.seqSize.toInt + lr.toInt
  same : t.literals = s.literals
  rest : t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize }
theorem ends (f : Fit s) (g : good s) (hn : s.nSeqs.toInt < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776) (h : syncs { s with seqSize := 0 } t h1 o win u ret pos lpos lr)
    (b : Before s hist h1 win) (hr : room s r) (hu : ¬ u = true → spare s) (h0 : s.maxSyncLen = 0 → ¬ s.outCap - s.out.len < min s.windowSize 131072) (hc : Cap s u r c)
    (he : (e.data.size : Int) = c.toInt) (ho : (o.data.size : Int) = e.data.size) : Ends s hist t o ret pos lpos lr := by
  have G := block_gives h f.window b
  have R := (roomy f hr hu h0 hc).2.2
  exact ⟨g, ⟨_, G, by rw [show o.data.size = c.toInt.toNat by omega]; exact R⟩, sum3 g G hn hl, by rw [h.2], h.2⟩
theorem rejected_ret (E : Ends s hist t o ret pos lpos lr) (h : ¬ ret = 0) : rejected s hist := by
  obtain ⟨sl, G, R⟩ := E.gives
  exact Block.Gives.refused (m := lims s) G (by rw [List.length_map, Array.length_toList]; exact R) fun _ => .inl (fun e : ret.toInt = 0 => h (Int64.toInt_inj.1 e))
theorem rejected_lim (E : Ends s hist t o ret pos lpos lr) (hr : ret = 0) (h : (lim s : Int) < (t.seqSize + lr).toInt) : rejected s hist := by
  obtain ⟨sl, G, R⟩ := E.gives
  refine Block.Gives.refused (m := lims s) G (by rw [List.length_map, Array.length_toList]; exact R) fun e => .inr (.inl ?_)
  rw [E.sums hr e] at h
  have := lims_le (s := s); dsimp only; omega
theorem rejected_used (E : Ends s hist t o ret pos lpos lr) (h : ¬ ((t.br.getD default).bitsRead.toNat : Int) = 64) : rejected s hist := by
  obtain ⟨sl, G, R⟩ := E.gives
  exact Block.Gives.refused (m := lims s) G (by rw [List.length_map, Array.length_toList]; exact R) fun e => .inr (.inr (by dsimp only; omega))
theorem over_max (f : 0 ≤ s.windowSize.toInt) (h : t.seqSize + lr > min s.windowSize 131072) : (lim s : Int) < (t.seqSize + lr).toInt := by
  have h : _ < _ := Int64.lt_iff_toInt_lt.1 h
  rw [mb_int f] at h; have := lim_le (s := s); omega
theorem over_limit (f : 0 ≤ s.outputLimit.toInt) (hl : s.limitToCap = true) (h : t.seqSize + lr > s.outputLimit) : (lim s : Int) < (t.seqSize + lr).toInt := by
  have h : _ < _ := Int64.lt_iff_toInt_lt.1 h
  have : lim s ≤ s.outputLimit.toInt.toNat := by unfold lim; rw [ite_eq_left hl]; omega
  omega
theorem indexes (E : Ends s hist t o ret pos lpos lr) (hr : ret = 0) (hu : ((t.br.getD default).bitsRead.toNat : Int) = 64) :
    (0 ≤ pos.toInt ∧ pos.toInt ≤ o.data.size) ∧ 0 ≤ lpos.toInt ∧ lpos.toInt ≤ s.literals.data.size := by
  obtain ⟨sl, G, -⟩ := E.gives
  have := Block.Gives.index G (by rw [hr]; rfl) (by dsimp only; omega)
  simpa using this
theorem spare_lit (h : spare s) : (s.literals.data.size : Int) + 32 ≤ s.litCap.toInt := by
  unfold spare at h; exact h.1
theorem mb_nonneg (h : 0 ≤ s.windowSize.toInt) : 0 ≤ (min s.windowSize 131072).toInt := by rw [mb_int h]; exact Int.natCast_nonneg _
/-! What `vcgen` says where two ways through the code meet. -/
theorem before_of {T : Type} {w : Int64} (h : (0 < s.dict.len ∧ ∃ a : Bool, (a = true → (hist.data.size : Int) = 0 ∧ (s.dict.data.size : Int) ≤ 9223372036854775807 - s.windowSize.toInt) ∧ ¬ (!a) = true ∧
    ∃ a, s = a ∧ ∃ (_ : T) (a_2 : sequenceDecs), s = a_2 ∧ h1 = a.dict ∧ w = s.windowSize + a_2.dict.len) ∨ ¬ 0 < s.dict.len ∧ h1 = hist ∧ w = s.windowSize) : Before s hist h1 w := by
  rcases h with ⟨h, a, c, d, _, rfl, -, _, rfl, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact .dict h (c (by simpa using d)).2
  · exact .hist h
theorem cap_of (h : (0 < s.dict.len ∧ ∃ y : PUnit, ∃ x : Int64, ((!u) = true ∧ x = min s.windowSize 131072 + 32 ∨ ¬ (!u) = true ∧ x = min s.windowSize 131072) ∧
    ∃ a, s = a ∧ ((x < r - a.out.len ∧ ∃ a, s = a ∧ c = a.out.len + x) ∨ ¬ x < r - a.out.len ∧ c = r)) ∨ ¬ 0 < s.dict.len ∧ c = r) : Cap s u r c := by
  rcases h with ⟨-, -, x, h, _, rfl, ⟨k, _, rfl, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩
  · rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact .slack (by simpa using h) k
    · exact .safe (by simpa using h) k
  · exact .all
  · exact .all
theorem zero_of {x : Bool} (h : (s.maxSyncLen = 0 ∧ ∃ a, s = a ∧ ∃ a_1, s = a_1 ∧ x = decide (a.outCap - a_1.out.len < min s.windowSize 131072)) ∨ ¬ s.maxSyncLen = 0 ∧ x = false)
    (k : ¬ x = true) (z : s.maxSyncLen = 0) : ¬ s.outCap - s.out.len < min s.windowSize 131072 := by
  rcases h with ⟨-, _, rfl, _, rfl, rfl⟩ | ⟨h, -⟩
  · simpa only [decide_eq_true_eq] using k
  · exact absurd z h
/-- Whether the block is above the output limit. -/
theorem limit_of {x : Bool} {b : Option bitReader} (e : t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize })
    (h : (t.limitToCap = true ∧ ∃ a, { t with br := b, seqSize := n } = a ∧ ∃ a_1, { t with br := b, seqSize := n } = a_1 ∧ x = decide (a_1.outputLimit < a.seqSize)) ∨ ¬ t.limitToCap = true ∧ x = false) :
    x = true ↔ s.limitToCap = true ∧ n > s.outputLimit := by
  have a : t.limitToCap = s.limitToCap := by rw [e]
  have b : t.outputLimit = s.outputLimit := by rw [e]
  rw [a] at h
  rcases h with ⟨h, _, rfl, _, rfl, rfl⟩ | ⟨h, rfl⟩
  · simp only [decide_eq_true_eq, b, h, true_and, gt_iff_lt]
  · simp [h]
theorem same_self : same s s := rfl
theorem wrote_nums {o' L O : Slice UInt8} (l1 : (L.data.size : Int) = Int64.toInt s.literals.len - lpos.toInt) (l2 : ∀ k : Nat, k < L.data.size → L.data[k]! = s.literals.data[lpos.toInt.toNat + k]!)
    (c1 : (o'.data.size : Int) = pos.toInt - Int64.toInt 0) (c2 : ∀ k : Nat, k < o'.data.size → o'.data[k]! = o.data[(Int64.toInt 0).toNat + k]!)
    (e1 : O.data.size = o'.data.size + L.data.size) (e2 : ∀ k : Nat, O.data[k]! = if k < o'.data.size then o'.data[k]! else L.data[k - o'.data.size]!)
    (p : (0 ≤ pos.toInt ∧ pos.toInt ≤ o.data.size) ∧ 0 ≤ lpos.toInt ∧ lpos.toInt ≤ s.literals.data.size) :
    nb L = (nb s.literals).drop lpos.toInt.toNat ∧ nb O = (nb o).take pos.toInt.toNat ++ (nb s.literals).drop lpos.toInt.toNat := by
  have z := lits32.2; have ll := len_int s.literals
  have A : nb L = (nb s.literals).drop lpos.toInt.toNat := by
    have := nb_eq (a := L) (b := s.literals) (p := 0) (q := lpos.toInt.toNat) (n := L.data.size) (by omega) (by omega) fun k hk => by rw [Nat.zero_add]; exact l2 k hk
    rwa [List.drop_zero, List.take_of_length_le (by rw [nb_len]; exact Nat.le_refl _), List.take_of_length_le (by rw [List.length_drop, nb_len]; omega)] at this
  have B : nb o' = (nb o).take pos.toInt.toNat := by
    have := nb_eq (a := o') (b := o) (p := 0) (q := 0) (n := o'.data.size) (by omega) (by omega) fun k hk => by rw [Nat.zero_add, c2 k hk, z, show (0 : Int).toNat + k = k by omega]
    rwa [List.drop_zero, List.drop_zero, List.take_of_length_le (by rw [nb_len]; exact Nat.le_refl _), show o'.data.size = pos.toInt.toNat by omega] at this
  refine ⟨A, ?_⟩
  rw [← A, ← B]
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < o'.data.size
  · rw [List.getElem?_append_left (by rw [nb_len]; exact hk), nb_some (by omega), nb_some hk, e2, ite_eq_left hk]
  · rw [List.getElem?_append_right (by rw [nb_len]; omega), nb_len]
    by_cases hk2 : k < O.data.size
    · rw [nb_some hk2, nb_some (by omega), e2, ite_eq_right hk]
    · rw [List.getElem?_eq_none (by rw [nb_len]; omega), List.getElem?_eq_none (by rw [nb_len]; omega)]
theorem written_of {o' L O : Slice UInt8} {b : Option bitReader} (E : Ends s hist t o ret pos lpos lr) (hr : ret = 0) (hu : ((t.br.getD default).bitsRead.toNat : Int) = 64) (f : 0 ≤ s.windowSize.toInt) (f2 : 0 ≤ s.outputLimit.toInt)
    (hm : ¬ min s.windowSize 131072 < t.seqSize + lr) (hl : ¬ (s.limitToCap = true ∧ t.seqSize + lr > s.outputLimit))
    (l1 : (L.data.size : Int) = Int64.toInt t.literals.len - lpos.toInt) (l2 : ∀ k : Nat, k < L.data.size → L.data[k]! = t.literals.data[lpos.toInt.toNat + k]!)
    (c1 : (o'.data.size : Int) = pos.toInt - Int64.toInt 0) (c2 : ∀ k : Nat, k < o'.data.size → o'.data[k]! = o.data[(Int64.toInt 0).toNat + k]!)
    (e1 : O.data.size = o'.data.size + L.data.size) (e2 : ∀ k : Nat, O.data[k]! = if k < o'.data.size then o'.data[k]! else L.data[k - o'.data.size]!) :
    written s hist { t with br := b, seqSize := t.seqSize + lr, literals := L, out := O } := by
  have sm := E.same; rw [sm] at l1 l2
  obtain ⟨A, B⟩ := wrote_nums l1 l2 c1 c2 e1 e2 (indexes E hr hu)
  obtain ⟨sl, G, -⟩ := E.gives
  have m : (t.seqSize + lr).toInt ≤ lim s := by
    rw [Int64.lt_iff_toInt_lt, mb_int f] at hm
    unfold lim; split
    · rename_i h; have : ¬ _ < _ := fun x => hl ⟨h, Int64.lt_iff_toInt_lt.2 x⟩; omega
    · omega
  have := Block.Gives.done (m := lim s) G (by rw [hr]; rfl) (by dsimp only; omega) (fun e => E.sums hr e) m
  refine ⟨?_, by have e := E.rest; rw [e]⟩
  show (blk s hist).Done (inp s) (lim s) (nb O) (nb L) _ _
  rw [A, B]; exact this
theorem limit_now {b : Option bitReader} (e : t = { s with br := t.br, prevOffset := t.prevOffset, seqSize := t.seqSize })
    (h : (t.limitToCap = true ∧ ∃ a, { t with br := b, seqSize := n } = a ∧ ∃ a_1, { t with br := b, seqSize := n } = a_1 ∧ true = decide (a_1.outputLimit < a.seqSize)) ∨ ¬ t.limitToCap = true ∧ False) :
    s.limitToCap = true ∧ n > s.outputLimit :=
  (limit_of (x := true) e (h.imp_right fun ⟨_, h⟩ => h.elim)).1 rfl
end decgo
