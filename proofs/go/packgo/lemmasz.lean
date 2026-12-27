import packgo.lemmasw
/-! What holds in huff0's `compress` once there is a new table. -/
open Go2Lean Std.WP Bridge Zstd.Written
namespace packgo
variable {d e v w s x y : Scratch} {src o q : Slice UInt8} {t : Slice cTableEntry} {want : Int64} {use four : Bool}
theorem two_like (T : two x src) (a : (view y).counts = (view x).counts) (b : (view y).syms = (view x).syms) (c : (view y).src = (view x).src) (d : (view y).log = (view x).log) : two y src := by
  have T : (view x).Two (B src) := T
  show (view y).Two (B src)
  exact ⟨by rw [a]; exact T.tally, by rw [a, b]; exact T.last, by rw [a, b]; exact T.two, by rw [c]; exact T.src, by rw [d]; exact T.log⟩
theorem coded_like (h : coded x src) (e : (view y).cur = (view x).cur) : coded y src := by
  have h : Code (view x).cur.lens (view x).cur.vals (view x).cur.L ∧ (view x).cur.L ≤ 11 ∧ Known (view x).cur.lens (B src) := h
  show Code (view y).cur.lens (view y).cur.vals (view y).cur.L ∧ (view y).cur.L ≤ 11 ∧ Known (view y).cur.lens (B src)
  rw [e]; exact h
/-- The table is new, and is not `prevTable` yet. -/
structure New (s v : Scratch) (src : Slice UInt8) (use : Bool) : Prop where
  during : during s v
  coded : coded v src
  two : two v src
  use : use = true → v.Reuse = 0 → knows v src
  sized : sized v
theorem use_like (h : use = true → x.Reuse = 0 → knows x src) (a : (view y).reuse = (view x).reuse) (b : (view y).prev = (view x).prev) : use = true → y.Reuse = 0 → knows y src := by
  intro u r
  have k := h u (reuse_allow.1 (a.symm.trans (reuse_allow.2 r)))
  unfold knows at k ⊢; rw [b]; exact k
theorem new_built (M : Mid s x src want use) : ∀ y, built x y src → New s y src use ∧ (y.Out.data.size : Int) = 0 := by
  intro y h
  have h : (view x).Built (view y) (B src) := h
  have q {α} (f : Pk → α) : f (view y) = f { view x with cur := (view y).cur } := congrArg f h.1
  refine ⟨⟨Pk.During.built M.during h, coded_built h, two_like M.two (q Pk.counts) (q Pk.syms) (q Pk.src) (q Pk.log), use_like M.use (q Pk.reuse) (q Pk.prev), sized_built h⟩, ?_⟩
  have e : (view y).out = (view x).out := q Pk.out
  have e := congrArg List.length e
  have a : (view y).out.length = y.Out.data.size := by simp
  have b : (view x).out.length = x.Out.data.size := by simp
  rw [a, b, M.out] at e
  exact congrArg Int.ofNat e
theorem new_next (N : New s x src use) : ∀ y, wrote x y → New s y src use := by
  intro y h
  have h : (view x).Wrote (view y) := h
  have q {α} (f : Pk → α) : f (view y) = f { view x with out := (view y).out } := congrArg f h
  exact ⟨Pk.During.wrote N.during h, coded_like N.coded (q Pk.cur), two_like N.two (q Pk.counts) (q Pk.syms) (q Pk.src) (q Pk.log), use_like N.use (q Pk.reuse) (q Pk.prev), by
    have a := congrArg (fun p : Pk => (p.cur.lens.length, p.syms)) h
    simp only [Prod.mk.injEq, List.length_map, Array.length_toList] at a
    exact a.1.trans (N.sized.trans a.2.symm)⟩
theorem new_none (N : New s x src use) : during s { x with OutTable := default } := by
  have D : (view s).During (view x) := N.during
  exact Pk.During.like D rfl rfl rfl rfl rfl rfl (show [] = _ from D.table.symm) rfl
/-- `v` is what `compressor` leaves, with the header as `OutTable`. -/
theorem new_dropped (N : New s x src use) : ∀ (v : Scratch) (o : Slice UInt8), wrote { x with OutTable := x.Out } v → during s { v with Out := o, OutTable := default } := by
  intro v o h
  have D : (view s).During (view x) := N.during
  have h : (view { x with OutTable := x.Out }).Wrote (view v) := h
  have q {α} (f : Pk → α) : f (view v) = f { view { x with OutTable := x.Out } with out := (view v).out } := congrArg f h
  exact Pk.During.like D (q Pk.reuse) (q Pk.prev) (q Pk.restore) (q Pk.most) (q Pk.clear) (q Pk.counts) (show [] = _ from D.table.symm) (q Pk.log)
theorem new_count (N : New s x src use) : (x.count.data.size : Int) = 256 := congrArg Int.ofNat (c_len.symm.trans N.two.tally256)
theorem new_syms (N : New s x src use) : (x.symbolLen.toNat : Int) ≤ 256 := Int.ofNat_le.2 N.two.nums.2.2.2.2.1
theorem new_size (N : New s x src use) {c : Slice UInt32} (z : (c.data.size : Int) = x.symbolLen.toNat) : (c.data.size : Int) ≤ x.cTable.data.size := by
  rw [z]; exact Int.ofNat_le.2 (size_built N.two N.coded)
theorem new_old (N : New s x src use) (h : (decide (x.Reuse = 0) && use) = true) : usable x src := usable_of N.during (N.use (used_both h).2 (used_both h).1)
theorem new_reused (N : New s x src use) (h : (decide (x.Reuse = 0) && use) = true) : ∀ (v : Scratch) (o : Slice UInt8) (b : Bool), wrote x v → laid four v src o → eq v.OutData o → b = true → (o.data.size : Int) < src.data.size → packs four s v src o b := by
  intro v o b w g e u hl; cases u; exact reused_ok N.during (N.use (used_both h).2 (used_both h).1).1 w g e hl
theorem new_coded' (N : New s x src use) : coded { x with OutTable := x.Out } src := coded_like N.coded rfl
theorem old_built (O : Old s t x) : ∀ y, built x y src → Old s t y := by
  intro y h
  have h : (view x).Built (view y) (B src) := h
  have p : y.prevTableLog = x.prevTableLog := UInt8.toNat_inj.1 (congrArg (fun x : Pk => x.prev.L) h.1)
  unfold Old; rw [p]; exact O
theorem streams_split {dst new src lens : List Nat} {L : Nat} (h : Streams four dst new src lens L) : ∃ bs, new = dst ++ bs := by
  unfold Streams at h; split at h
  · obtain ⟨-, bs, h, -⟩ := h; exact ⟨bs, h⟩
  · obtain ⟨bs, h, -⟩ := h; exact ⟨bs, h⟩
theorem table_out (h : wrote { x with OutTable := x.Out } v) : B v.OutTable = B x.Out := by
  have h : (view { x with OutTable := x.Out }).Wrote (view v) := h
  exact (congrArg Pk.table h : _)
theorem table_le : ∀ x : Scratch, wrote { x with OutTable := x.Out } v → streams four v x.Out src o → v.OutTable.len.toInt ≤ o.len.toInt := by
  intro x h g
  obtain ⟨bs, g⟩ := streams_split (show Streams four (B x.Out) (B o) (B src) _ _ from g)
  rw [← table_out h] at g
  have g := congrArg List.length g
  rw [List.length_append, B_len, B_len] at g
  rw [len_int, len_int]; omega
theorem tail_of {a : Slice UInt8} {bs : List Nat} (h : B o = B a ++ bs) (dq : (q.data.size : Int) = o.len.toInt - a.len.toInt) (e : ∀ k : Nat, k < q.data.size → q.data[k]! = o.data[a.len.toInt.toNat + k]!) :
    B o = B a ++ B q := by
  rw [len_int, len_int] at dq
  rw [len_int, Int.toNat_natCast] at e
  have l := congrArg List.length h
  rw [List.length_append, B_len, B_len] at l
  rw [h]; congr 1
  apply List.ext_getElem?; intro k
  by_cases hk : k < q.data.size
  · rw [b_at hk, e k hk, ← b_at (s := o) (by omega), h, List.getElem?_append_right (by rw [B_len]; omega), B_len, Nat.add_sub_cancel_left]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [B_len]; omega)]
/-- The new table is used, and becomes `prevTable`. -/
theorem new_fresh (N : New s x src use) (g : begun s src) (hd : headed x) (O : Old s t v) : wrote { x with OutTable := x.Out } v → streams four v x.Out src o → (o.data.size : Int) < src.data.size →
    (q.data.size : Int) = o.len.toInt - v.OutTable.len.toInt → (∀ k : Nat, k < q.data.size → q.data[k]! = o.data[v.OutTable.len.toInt.toNat + k]!) →
    packs four s { v with Out := o, OutData := q, prevTableLog := v.actualTableLog, prevTable := v.cTable, oldTable := t, oldTableLog := v.prevTableLog, canRestore := true, cTable := default } src o false := by
  intro h st l dq e
  have D : (view s).During (view x) := N.during
  have T := table_out h
  have h : (view { x with OutTable := x.Out }).Wrote (view v) := h
  have r {α} (f : Pk → α) : f (view v) = f { view { x with OutTable := x.Out } with out := (view v).out } := congrArg f h
  have c : (view v).cur = (view x).cur := r Pk.cur
  have K : Code (view x).cur.lens (view x).cur.vals (view x).cur.L ∧ (view x).cur.L ≤ 11 ∧ Known (view x).cur.lens (B src) := N.coded
  have st : Streams four (B x.Out) (B o) (B src) (view v).cur.lens (view v).cur.L := st
  rw [c] at st
  obtain ⟨bs, sp⟩ := streams_split st
  rw [← T] at sp st
  have hd : Appended [] (B x.Out) (view x).cur.lens (view x).cur.L := hd
  rw [← T] at hd
  refine Pk.During.fresh (x := view x) D K.1 K.2.1 ?_ hd st (tail_of sp dq e) (by rw [B_len, B_len]; omega) (r Pk.reuse) c O (show (view s).Begun (B src) from g).prev rfl (Eq.trans (r Pk.most) D.most) (Eq.trans (r Pk.clear) D.clear)
  intro z
  have n := N.two.nums
  have : ∃ b, b ∈ B src := List.exists_mem_of_ne_nil _ (by intro q; have a := n.1; have b := n.2.1; rw [q] at b; rw [b] at a; exact absurd a (by decide))
  obtain ⟨b, hb⟩ := this
  have := (K.2.2 b hb).1; rw [z] at this; exact absurd this (Nat.not_lt_zero _)
theorem len_ge {α} [Inhabited α] {s : Slice α} : 0 ≤ Int64.toInt s.len := by rw [len_int]; exact Int.natCast_nonneg _
theorem table_fits {r : Option Err} (h : wrote { x with OutTable := x.Out } v) (g : r = none → streams four v x.Out src o) (n : ¬ r.isSome = true) : v.OutTable.len.toInt ≤ o.len.toInt :=
  table_le x h (g (Option.not_isSome_iff_eq_none.1 n))
theorem finish_log (N : New s x src use) (h : wrote { x with OutTable := x.Out } v) : (v.TableLog.toNat : Int) = s.TableLog.toNat :=
  (Int.ofNat_inj.2 (congrArg Pk.log (show view v = { view { x with OutTable := x.Out } with out := (view v).out } from h))).trans (show (x.TableLog.toNat : Int) = s.TableLog.toNat from during.log N.during)
/-- The end of `compress`. -/
theorem finish {r : Option Err} (N : New s x src use) (g : begun s src) (hd : r = none → headed x ∧ (x.Out.data.size : Int) ≤ 129) (n : ¬ r.isSome = true) (O : Old s t x) (w : want.toInt ≤ src.data.size) :
    ∀ (v : Scratch) (o q : Slice UInt8) (r' : Option Err), wrote { x with OutTable := x.Out } v → (r' = none → streams four v x.Out src o) → ¬ r'.isSome = true → ¬ want ≤ o.len →
    (q.data.size : Int) = o.len.toInt - v.OutTable.len.toInt → (∀ k : Nat, k < q.data.size → q.data[k]! = o.data[v.OutTable.len.toInt.toNat + k]!) →
    ready { v with Out := o, OutData := q, prevTableLog := v.actualTableLog, prevTable := v.cTable, oldTable := t, oldTableLog := v.prevTableLog, canRestore := true, cTable := default } ∧
    packs four s { v with Out := o, OutData := q, prevTableLog := v.actualTableLog, prevTable := v.cTable, oldTable := t, oldTableLog := v.prevTableLog, canRestore := true, cTable := default } src o false := by
  intro v o q r' h st n' l dq e
  have O' : Old s t v := old_wrote (x := { x with OutTable := x.Out }) O h
  rw [Int64.le_iff_toInt_le, len_int] at l
  have P := new_fresh (q := q) (o := o) N g (hd (Option.not_isSome_iff_eq_none.1 n)).1 O' h (st (Option.not_isSome_iff_eq_none.1 n')) (by omega) dq e
  refine ⟨⟨(show Packs _ _ _ _ _ _ from P).1, ?_⟩, P⟩
  have h : view v = { view { x with OutTable := x.Out } with out := (view v).out } := h
  have c : (view v).counts = { view { x with OutTable := x.Out } with out := (view v).out }.counts := congrArg Pk.counts h
  show (view v).counts.length = 256
  rw [c]; exact N.two.tally256
end packgo
