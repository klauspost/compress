import fsego.lemmasb
import Bridge.Step
/-! What the loops of fse's `decompress` keep. -/
open Go2Lean Std.WP Bridge
set_option linter.unusedVariables false
namespace fsego
open Zstd.Input hiding num
open Zstd.Fse
abbrev wt (s : Slice UInt8) : List Nat := s.data.toList.map (·.toNat)
/-- The weights `out` have come, the states `a` and `b` are next, and `r` has at least 64 - `k` bits loaded, or all. -/
structure Pos (d : Scratch) (s : Slice UInt8) (out : List Nat) (a b : UInt16) (r : bitReader) (k : Nat) : Prop where
  same : r.«in» = s
  valid : valid d
  table : table d
  log : d.actualTableLog.toNat ≤ 6
  at' : At d.actualTableLog.toNat (pr d) (wt s) out a.toNat b.toNat (bs r)
  low : r.off.toNat = 0 ∨ r.bitsRead.toNat ≤ k
variable {d : Scratch} {s : Slice UInt8} {out : List Nat} {a b : UInt16} {r r' : bitReader} {k : Nat} {e e' : decoder} {x : UInt8}
theorem Pos.here (h : Pos d s out a b r k) : (⟨(d.decTable.data[a.toNat]!).symbol.toNat, (d.decTable.data[a.toNat]!).nbBits.toNat, (d.decTable.data[a.toNat]!).newState.toNat⟩ : Cell) = cell d.actualTableLog.toNat (pr d) a.toNat :=
  h.table.2.1 _ h.at'.states.1
theorem Pos.there (h : Pos d s out a b r k) : (⟨(d.decTable.data[b.toNat]!).symbol.toNat, (d.decTable.data[b.toNat]!).nbBits.toNat, (d.decTable.data[b.toNat]!).newState.toNat⟩ : Cell) = cell d.actualTableLog.toNat (pr d) b.toNat :=
  h.table.2.1 _ h.at'.states.2
theorem Pos.state (h : Pos d s out a b r k) : (a.toNat : Int) < d.decTable.data.size := by rw [h.table.1]; exact Int.ofNat_lt.2 h.at'.states.1
theorem Pos.other (h : Pos d s out a b r k) : (b.toNat : Int) < d.decTable.data.size := by rw [h.table.1]; exact Int.ofNat_lt.2 h.at'.states.2
theorem Pos.bits (h : Pos d s out a b r k) : (d.decTable.data[a.toNat]!).nbBits.toNat ≤ 6 := by
  have c := congrArg Cell.bits h.here; have := bits_le d.actualTableLog.toNat (pr d) a.toNat; have := h.log; dsimp only at c; omega
theorem Pos.bits16 (h : Pos d s out a b r k) : ((d.decTable.data[a.toNat]!).nbBits.toNat : Int) ≤ 16 := by have := h.bits; omega
theorem Pos.some (h : Pos d s out a b r k) (z : d.zeroBits = false) : (1 : Int) ≤ (d.decTable.data[a.toNat]!).nbBits.toNat := by
  have c := congrArg Cell.bits h.here; have q : 0 < (cell d.actualTableLog.toNat (pr d) a.toNat).bits := h.table.2.2 z a.toNat h.at'.states.1; dsimp only at c; omega
theorem Pos.reads (h : Pos d s out a b r k) : reads r := by have := h.at'.ok; show Zstd.Dec.Bits.Ok _ (nb r.«in»); rw [h.same]; exact this
theorem Pos.used (h : Pos d s out a b r k) : r.bitsRead.toNat ≤ 64 := h.at'.used
theorem Pos.can (h : Pos d s out a b r k) (hk : k ≤ 58) : can r (d.decTable.data[a.toNat]!).nbBits := by have := h.bits; have := h.low; show _ ∨ _; omega
/-- The reader loads more. -/
theorem Pos.fill (h : Pos d s out a b r k) (f : filled r r') : Pos d s out a b r' 32 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  have u := h.used
  have u' : r'.bitsRead.toNat ≤ 64 := by omega
  refine ⟨f1.trans h.same, h.valid, h.table, h.log, h.at'.fill (by have := f2; rw [h.same] at this; exact this) u' ?_, f4⟩
  show 8 * r'.off.toNat + 64 - r'.bitsRead.toNat = 8 * r.off.toNat + 64 - r.bitsRead.toNat; omega
/-- One symbol. `none` is a state that needs bits at the end of the stream: then `finished` says so. -/
theorem Pos.step (h : Pos d s out e.state b r k) (hk : k ≤ 58) (n : ¬ ((64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[e.state.toNat]!).nbBits.toNat : Int)))
    (g : stepped e e' r r' d.decTable x) (u : ¬ 64 < r'.bitsRead) : Pos d s (out ++ [x.toNat]) b e'.state r' (k + 6) := by
  obtain ⟨g1, y, ⟨g2, g3, g4, g5⟩, g6⟩ := g
  have c := h.here; have b6 := h.bits; have l := h.low; have u0 := h.used
  have u' : r'.bitsRead.toNat ≤ 64 := Nat.not_lt.1 fun q => u (UInt8.lt_iff_toNat_lt.2 q)
  have o := h.at'.ok
  have ro : r'.off = r.off ∧ r'.value = r.value ∧ r'.«in» = r.«in» := by rw [g2]; exact ⟨rfl, rfl, rfl⟩
  have us : r'.bitsRead.toNat = r.bitsRead.toNat + (d.decTable.data[e.state.toNat]!).nbBits.toNat := by
    by_cases q : r.bitsRead.toNat < 64
    · exact g4 q
    · rw [g5 (by omega)]; omega
  have q := h.at'.step (r' := bs r') h.valid.2.2 (by rw [← c]; show _ ≤ 8 * r.off.toNat + 64 - r.bitsRead.toNat; dsimp only; omega)
    ⟨by show r'.value.toNat = _ / 2 ^ (8 * r'.off.toNat) % _; rw [ro.1, ro.2.1]; exact o.value, by show r'.off.toNat ≤ _; rw [ro.1]; exact o.cursor, .inl u'⟩ u'
    (by rw [← c]; show 8 * r'.off.toNat + 64 - r'.bitsRead.toNat = 8 * r.off.toNat + 64 - r.bitsRead.toNat - _; rw [ro.1]; dsimp only; omega)
  rw [← c] at q; dsimp only at q
  have lt := q.states.2
  have p : 2 ^ d.actualTableLog.toNat ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) h.log
  have g3 : y.toNat = value (d.decTable.data[e.state.toNat]!).nbBits.toNat (below (Zstd.Huff.stream (wt s)) (bs r).at) := by rw [← h.same]; exact g3
  have e1 : e'.state.toNat = (d.decTable.data[e.state.toNat]!).newState.toNat + value (d.decTable.data[e.state.toNat]!).nbBits.toNat (below (Zstd.Huff.stream (wt s)) (bs r).at) := by
    rw [g6, UInt16.toNat_add, g3]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨ro.2.2.trans h.same, h.valid, h.table, h.log, ?_, by rw [ro.1]; omega⟩
  rw [e1, g1]; exact q
/-- The last two symbols, if the state has no bits left. -/
theorem Pos.end (h : Pos d s out a b r k) (n : (64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[a.toNat]!).nbBits.toNat : Int)) :
    Decoded d.actualTableLog.toNat (pr d) (wt s) (out ++ [(d.decTable.data[a.toNat]!).symbol.toNat, (d.decTable.data[b.toNat]!).symbol.toNat]) := by
  have q := h.at'.end (by rw [← h.here]; show 8 * r.off.toNat + 64 - r.bitsRead.toNat < _; dsimp only; omega)
  rwa [← h.here, ← h.there] at q
/-- And if it has only some of them. -/
theorem Pos.past (h : Pos d s out e.state b r k) (g : stepped e e' r r' d.decTable x) (u : 64 < r'.bitsRead) (hk : k ≤ 58) :
    Decoded d.actualTableLog.toNat (pr d) (wt s) (out ++ [x.toNat, (d.decTable.data[b.toNat]!).symbol.toNat]) := by
  obtain ⟨g1, y, ⟨g2, g3, g4, g5⟩, g6⟩ := g
  have b6 := h.bits; have l := h.low; have u0 := h.used
  have u' : 64 < r'.bitsRead.toNat := UInt8.lt_iff_toNat_lt.1 u
  have us : r.bitsRead.toNat < 64 := Nat.not_le.1 fun q => by rw [g5 q] at u'; omega
  have := g4 us
  have q := h.at'.end (by rw [← h.here]; show 8 * r.off.toNat + 64 - r.bitsRead.toNat < _; dsimp only; omega)
  rw [← h.here, ← h.there] at q
  rw [g1]; exact q
/-- A state that was not at the end is not there after `fill`. -/
theorem Pos.still {n : Int} (h : Pos d s out a b r k) (f : filled r r') (q : ¬ ((64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < n)) : ¬ ((64 ≤ (r'.bitsRead.toNat : Int) ∧ (r'.off.toNat : Int) = 0) ∧ 0 < n) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f; have := h.used; omega
/-! ### The main loop -/
/-- `k` bits of `value` are used at most, also at the end of the stream. -/
structure Mid (d : Scratch) (s : Slice UInt8) (out : List Nat) (a b : UInt16) (r : bitReader) (k : Nat) : Prop where
  pos : Pos d s out a b r k
  used : r.bitsRead.toNat ≤ k
  small : k ≤ 38
theorem Mid.lt (h : Mid d s out a b r k) : (r.bitsRead.toNat : Int) < 64 := by have := h.used; have := h.small; omega
theorem Mid.can (h : Mid d s out a b r k) : can r (d.decTable.data[a.toNat]!).nbBits := h.pos.can (by have := h.small; omega)
theorem Mid.load (h : Pos d s out a b r k) (h4 : (4 : Int) ≤ r.off.toNat) (f : filled r r') : Mid d s out a b r' 32 := by
  refine ⟨h.fill f, ?_, by omega⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f; have := h.used; omega
/-- A symbol: of this one the rest of the loop needs only that `off` stays. -/
theorem Mid.next (h : Mid d s out e.state b r k) (g : stepped e e' r r' d.decTable x) : Pos d s (out ++ [x.toNat]) b e'.state r' (k + 6) ∧ r'.bitsRead.toNat ≤ k + 6 ∧ r'.off = r.off := by
  have b6 := h.pos.bits; have u := h.used; have q := h.small
  have us : r'.bitsRead.toNat ≤ k + 6 := by obtain ⟨g1, y, ⟨g2, g3, g4, g5⟩, g6⟩ := g; have := g4 (by omega); omega
  refine ⟨h.pos.step (by omega) (by omega) g fun q => ?_, us, by obtain ⟨g1, y, ⟨g2, g3, g4, g5⟩, g6⟩ := g; rw [g2]⟩
  have := UInt8.lt_iff_toNat_lt.1 q; have : (64 : UInt8).toNat = 64 := rfl; omega
theorem Mid.one (h : Mid d s out e.state b r 32) (g : stepped e e' r r' d.decTable x) : Mid d s (out ++ [x.toNat]) b e'.state r' 38 := ⟨(h.next g).1, (h.next g).2.1, by omega⟩
theorem Mid.two (h : Mid d s out e.state b r 38) (g : stepped e e' r r' d.decTable x) : Pos d s (out ++ [x.toNat]) b e'.state r' 44 := (h.next g).1
theorem off_stays (h : (4 : Int) ≤ r.off.toNat) (g : stepped e e' r r' d.decTable x) : (4 : Int) ≤ r'.off.toNat := by obtain ⟨g1, y, ⟨g2, -⟩, -⟩ := g; rw [g2]; exact h
theorem off_eight (h : 8 ≤ r.off) : (4 : Int) ≤ r.off.toNat := by have := UInt64.le_iff_toNat_le.1 h; have : (8 : UInt64).toNat = 8 := rfl; omega
theorem off_four (h : 8 ≤ r.off) (f : filled r r') : (4 : Int) ≤ r'.off.toNat := by have := UInt64.le_iff_toNat_le.1 h; have : (8 : UInt64).toNat = 8 := rfl; have := f.2.2.2.2.1; omega

/-! `tmp`. -/
variable {t t1 t2 t3 t4 : Slice UInt8} {off : UInt8} {s1 s2 : decoder} {x1 x2 x3 x4 : UInt8}
theorem Pos.of (h : turning d s t off s1 s2 r) (hv : fsego.valid d) (ht : fsego.table d) (hl : (d.actualTableLog.toNat : Int) ≤ 6) : Pos d s ((wt t).take off.toNat) s1.state s2.state r 64 :=
  ⟨h.1, hv, ht, by omega, h.2.1, .inr h.2.1.used⟩
theorem off_le (h : turning d s t off s1 s2 r) : off.toNat % 4 = 0 ∧ off.toNat ≤ 252 := by have := h.2.2; have := off.toNat_lt; omega
theorem off_int (h : turning d s t off s1 s2 r) {j : Nat} (hj : j ≤ 3) : (conv (off + UInt8.ofNat j) : Int64).toInt = off.toNat + j := by
  have := off_le h
  rw [conv8_i, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
theorem tmp_ok (h : turning d s t off s1 s2 r) (hs : (t.data.size : Int) = 256) (j : Nat) (hj : j ≤ 3) : 0 ≤ (conv (off + UInt8.ofNat j) : Int64).toInt ∧ (conv (off + UInt8.ofNat j) : Int64).toInt < t.data.size := by
  have := off_le h; rw [off_int h hj]; omega
theorem put_at {i : Int64} {n : Nat} (hs : t1.data.size = t.data.size) (h : ∀ k : Nat, t1.data[k]! = if k = i.toInt.toNat then x else t.data[k]!) (e : i.toInt.toNat = n) (hn : n < t.data.size) :
    (wt t1).take (n + 1) = (wt t).take n ++ [x.toNat] := by
  have g (k : Nat) (hk : k < t.data.size) : (wt t1)[k]? = some (if k = n then x else t.data[k]!).toNat := by rw [← e, ← h k]; simp [hk, hs]
  have g' (k : Nat) (hk : k < t.data.size) : (wt t)[k]? = some (t.data[k]!).toNat := by simp [hk]
  rw [List.take_add_one, g n hn, ite_eq_left rfl]
  congr 1
  refine List.ext_getElem? fun k => ?_
  by_cases q : k < n
  · rw [List.getElem?_take_of_lt q, List.getElem?_take_of_lt q, g k (by omega), g' k (by omega), ite_eq_right (by omega)]
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
/-- One round. -/
theorem round (h : turning d s t off s1 s2 r) (hs : (t.data.size : Int) = 256)
    (p1 : t1.data.size = t.data.size) (q1 : ∀ k : Nat, t1.data[k]! = if k = (conv (off + 0) : Int64).toInt.toNat then x1 else t.data[k]!)
    (p2 : t2.data.size = t1.data.size) (q2 : ∀ k : Nat, t2.data[k]! = if k = (conv (off + 1) : Int64).toInt.toNat then x2 else t1.data[k]!)
    (p3 : t3.data.size = t2.data.size) (q3 : ∀ k : Nat, t3.data[k]! = if k = (conv (off + 2) : Int64).toInt.toNat then x3 else t2.data[k]!)
    (p4 : t4.data.size = t3.data.size) (q4 : ∀ k : Nat, t4.data[k]! = if k = (conv (off + 3) : Int64).toInt.toNat then x4 else t3.data[k]!) :
    (wt t4).take (off.toNat + 4) = (wt t).take off.toNat ++ [x1.toNat] ++ [x2.toNat] ++ [x3.toNat] ++ [x4.toNat] ∧ (t4.data.size : Int) = 256 := by
  have o := off_le h
  have i (j : Nat) (hj : j ≤ 3) : (conv (off + UInt8.ofNat j) : Int64).toInt.toNat = off.toNat + j := by rw [off_int h hj]; omega
  refine ⟨?_, by omega⟩
  rw [put_at p4 q4 (i 3 (by omega)) (by omega), put_at p3 q3 (i 2 (by omega)) (by omega), put_at p2 q2 (i 1 (by omega)) (by omega), put_at p1 q1 (i 0 (by omega)) (by omega), Nat.add_zero]
theorem four_off (h : turning d s t off s1 s2 r) (z : ¬ off + 4 = 0) : (off + 4).toNat = off.toNat + 4 := by
  have o := off_le h
  have : ¬ (off + 4).toNat = 0 := fun q => z (UInt8.toNat_inj.1 q)
  rw [UInt8.toNat_add, show (4 : UInt8).toNat = 4 from rfl] at *; omega
theorem turned_round {s1' s2' : decoder} (h : turning d s t off s1 s2 r) (z : ¬ off + 4 = 0) (e : (wt t4).take (off.toNat + 4) = out ∧ (t4.data.size : Int) = 256) (p : Pos d s out s1'.state s2'.state r' k) :
    turning d s t4 (off + 4) s1' s2' r' := by
  have f := four_off h z; have o := off_le h
  refine ⟨p.same, ?_, by omega⟩
  rw [f]; have := p.at'; rwa [← e.1] at this
theorem measure_round (h : turning d s t off s1 s2 r) (z : ¬ off + 4 = 0) : (256 - ((off + 4).toNat : Int)).toNat < (256 - (off.toNat : Int)).toNat := by have := four_off h z; have := off_le h; omega
theorem Pos.many (p : Pos d s out a b r k) (h : 255 ≤ out.length) : nothing d s := fun ws hw => p.at'.many h hw
theorem full_none (h : turning d s t off s1 s2 r) (z : off + 4 = 0) (e : (wt t4).take (off.toNat + 4) = out ∧ (t4.data.size : Int) = 256) (p : Pos d s out a b r' k) : nothing d s := by
  have o := off_le h
  have q := congrArg UInt8.toNat z
  rw [UInt8.toNat_add, show (4 : UInt8).toNat = 4 from rfl, show (0 : UInt8).toNat = 0 from rfl] at q
  refine p.many ?_
  rw [← e.1, List.length_take, List.length_map, Array.length_toList]; omega
/-! ### The start -/
variable {r0 r1 r2 : bitReader} {l : UInt8}
theorem ok_of {α : Type} {e : Option α} {P : Prop} (h : e.isSome = false) (k : e = none → P) : P := k (Option.isSome_eq_false_iff.1 h |> Option.isNone_iff_eq_none.1)
theorem starts.reads (h : starts r0 s) : fsego.reads r0 := by have := h.2.1; rwa [← h.1] at this
theorem starts.can (h : starts r0 s) (hl : (l.toNat : Int) ≤ 6) : fsego.can r0 l := by have := h.2.2.2.1; show _ ∨ _; omega
theorem starts.next {x : UInt16} (h : starts r0 s) (hl : (l.toNat : Int) ≤ 6) (g : got r0 r1 l x) : fsego.reads r1 ∧ fsego.can r1 l := by
  obtain ⟨g2, g3, g4, g5⟩ := g
  have a := h.2.2.2.1; have o := h.reads; have u := h.2.2.1
  have e : r1.off = r0.off ∧ r1.value = r0.value ∧ r1.«in» = r0.«in» := by rw [g2]; exact ⟨rfl, rfl, rfl⟩
  have z : r1.off.toNat = 0 ∨ r1.bitsRead.toNat ≤ 14 := by
    rw [e.1]; by_cases q : r0.bitsRead.toNat < 64
    · have := g4 q; omega
    · omega
  refine ⟨⟨?_, ?_, by dsimp only; omega⟩, by show _ ∨ _; omega⟩
  · show r1.value.toNat = Zstd.Huff.stream (nb r1.«in») / 2 ^ (8 * r1.off.toNat) % _; rw [e.1, e.2.1, e.2.2]; exact o.value
  · show r1.off.toNat ≤ (nb r1.«in»).length; rw [e.1, e.2.2]; exact o.cursor
theorem short_iff (h : starts r0 s) (hs : (s.data.size : Int) < 1099511627776) (hl : (l.toNat : Int) ≤ 6) : (64 - conv r0.bitsRead + 8 * r0.off < 2 * (conv l : UInt64)) ↔ (bs r0).at < 2 * l.toNat := by
  have o := reads_off h.reads; rw [h.1] at o; have u := h.2.2.1
  have e1 : (64 - (conv r0.bitsRead : UInt64)).toNat = 64 - r0.bitsRead.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, conv8_64]; exact u), conv8_64]; rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e2' : (2 : UInt64).toNat = 2 := rfl
  have e2 : (8 * r0.off).toNat = 8 * r0.off.toNat := by rw [UInt64.toNat_mul, e8]; omega
  have e3 : (2 * (conv l : UInt64)).toNat = 2 * l.toNat := by rw [UInt64.toNat_mul, conv8_64, e2']; omega
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, e1, e2, e3]
  show _ ↔ 8 * r0.off.toNat + 64 - r0.bitsRead.toNat < _
  omega
theorem short_nothing (h : starts r0 s) (hs : (s.data.size : Int) < 1099511627776) (hl : (d.actualTableLog.toNat : Int) ≤ 6) (c : 64 - conv r0.bitsRead + 8 * r0.off < 2 * (conv d.actualTableLog : UInt64)) : nothing d s :=
  fun ws _ => short_none (r0 := bs r0) nb_lt (fun _ => h.2.2.2.2.1) ((short_iff h hs hl).1 c) ws
theorem empty_nothing (h : empty s) : nothing d s := fun ws _ k => k.1 (by rw [last_getD]; exact h)
theorem turning_start (h : starts r0 s) (g1 : got r0 r1 d.actualTableLog s1.state) (g2 : got r1 r2 d.actualTableLog s2.state) (hv : fsego.valid d) (hs : (s.data.size : Int) < 1099511627776)
    (hl : (d.actualTableLog.toNat : Int) ≤ 6) (c : ¬ 64 - conv r0.bitsRead + 8 * r0.off < 2 * (conv d.actualTableLog : UInt64)) : turning d s t 0 s1 s2 r2 := by
  have c : ¬ 8 * r0.off.toNat + 64 - r0.bitsRead.toNat < 2 * d.actualTableLog.toNat := fun q => c ((short_iff h hs hl).2 q)
  have l5 := hv.nums.2.2.2.1
  have u := h.2.2.1; have a := h.2.2.2.1; have o := h.2.1
  obtain ⟨a2, a3, a4, a5⟩ := g1; obtain ⟨b2, b3, b4, b5⟩ := g2
  have e : r1.off = r0.off ∧ r1.value = r0.value ∧ r1.«in» = r0.«in» := by rw [a2]; exact ⟨rfl, rfl, rfl⟩
  have e' : r2.off = r1.off ∧ r2.value = r1.value ∧ r2.«in» = r1.«in» := by rw [b2]; exact ⟨rfl, rfl, rfl⟩
  have u1 := a4 (by omega); have u2 := b4 (by omega)
  refine ⟨(e'.2.2.trans e.2.2).trans h.1, ?_, rfl⟩
  have q := At.start (L := d.actualTableLog.toNat) (c := pr d) (l := wt s) nb_lt h.2.2.2.2.2 (r0 := bs r0) (r1 := bs r1) (r2 := bs r2) h.2.2.2.2.1 (Nat.not_lt.1 c)
    (by show 8 * r1.off.toNat + 64 - r1.bitsRead.toNat = 8 * r0.off.toNat + 64 - r0.bitsRead.toNat - _; rw [e.1]; omega)
    (by show 8 * r2.off.toNat + 64 - r2.bitsRead.toNat = 8 * r1.off.toNat + 64 - r1.bitsRead.toNat - _; rw [e'.1, e.1]; omega)
    ⟨by show r2.value.toNat = _ / 2 ^ (8 * r2.off.toNat) % _; rw [e'.1, e'.2.1, e.1, e.2.1]; exact o.value, by show r2.off.toNat ≤ _; rw [e'.1, e.1]; exact o.cursor, .inl (by show r2.bitsRead.toNat ≤ 64; omega)⟩ (by show r2.bitsRead.toNat ≤ 64; omega)
  rw [a3, b3, e.2.2, h.1]; exact q
theorem unchanged.eq {d e : Scratch} (h : unchanged d e) : e = d := h
theorem le16 (h : (l.toNat : Int) ≤ 6) : (l.toNat : Int) ≤ 16 := by omega
/-! ### Sizes -/
theorem sz (h : t1.data.size = t.data.size) (hs : (t.data.size : Int) = 256) : (t1.data.size : Int) = 256 := by omega
theorem tmp_lt (h : turning d s t off s1 s2 r) (j : Nat) (hj : j ≤ 3) (hs : (t1.data.size : Int) = 256) : (conv (off + UInt8.ofNat j) : Int64).toInt < t1.data.size := by have := off_le h; rw [off_int h hj]; omega
theorem is256 {n : Int} (h : n = Int64.toInt 256) : n = 256 := h
theorem unchanged_refl : unchanged d d := rfl
theorem tmp_in (h : turning d s t off s1 s2 r) (hs : (t.data.size : Int) = 256) :
    0 ≤ (conv (off + 0) : Int64).toInt ∧ 0 ≤ (conv (off + 1) : Int64).toInt ∧ 0 ≤ (conv (off + 2) : Int64).toInt ∧ 0 ≤ (conv (off + 3) : Int64).toInt :=
  ⟨(tmp_ok h hs 0 (by decide)).1, (tmp_ok h hs 1 (by decide)).1, (tmp_ok h hs 2 (by decide)).1, (tmp_ok h hs 3 (by decide)).1⟩
theorem tmp_lt0 (h : turning d s t off s1 s2 r) (hs : (t1.data.size : Int) = 256) : (conv (off + 0) : Int64).toInt < t1.data.size := tmp_lt h 0 (by decide) hs
theorem tmp_lt1 (h : turning d s t off s1 s2 r) (hs : (t1.data.size : Int) = 256) : (conv (off + 1) : Int64).toInt < t1.data.size := tmp_lt h 1 (by decide) hs
theorem tmp_lt2 (h : turning d s t off s1 s2 r) (hs : (t1.data.size : Int) = 256) : (conv (off + 2) : Int64).toInt < t1.data.size := tmp_lt h 2 (by decide) hs
theorem tmp_lt3 (h : turning d s t off s1 s2 r) (hs : (t1.data.size : Int) = 256) : (conv (off + 3) : Int64).toInt < t1.data.size := tmp_lt h 3 (by decide) hs
theorem all_ok (h : (t.data.size : Int) = 0) (hs : (t1.data.size : Int) = 256) : t.data.size + t1.data.size < 9223372036854775808 := by omega
theorem full_over {lim : Int64} (h : (t.data.size : Int) = 0) (hs : (t1.data.size : Int) = 256) (e : t2.data.size = t.data.size + t1.data.size) (l : lim.toInt = 255) (n : ¬ lim ≤ t2.len) : False := by
  refine n (Int64.le_iff_toInt_le.2 ?_); rw [len_int]; omega
theorem push_ok (h : (t.data.size : Int) < 255) : t.data.size + 1 < 9223372036854775808 := by omega
theorem push_ok2 (e : t1.data.size = t.data.size + 1) (h : (t.data.size : Int) < 255) : t1.data.size + 1 < 9223372036854775808 := by omega
theorem push_ok3 (e' : t2.data.size = t1.data.size + 1) (e : t1.data.size = t.data.size + 1) (h : (t.data.size : Int) < 255) : t2.data.size + 1 < 9223372036854775808 := by omega

/-! ### The final loop -/
variable {v : Scratch} {o : Slice UInt8} {y : UInt8}
theorem pushed (h : t1.data.size = t.data.size + 1) (g : ∀ k : Nat, t1.data[k]! = if k = t.data.size then x else t.data[k]!) : wt t1 = wt t ++ [x.toNat] := by
  refine List.ext_getElem? fun k => ?_
  rcases Nat.lt_trichotomy k t.data.size with q | q | q
  · rw [List.getElem?_append_left (by simpa using q)]
    have := g k; rw [ite_eq_right (by omega)] at this
    simp [q, show k < t1.data.size by omega] at this ⊢; rw [this]
  · have := g k; rw [ite_eq_left q] at this
    simp [q, h] at this ⊢; rw [this]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
theorem same.eqs (q : fsego.same d v) : v.actualTableLog = d.actualTableLog ∧ v.norm = d.norm ∧ v.symbolLen = d.symbolLen ∧ v.decTable = d.decTable ∧ v.zeroBits = d.zeroBits ∧ v.DecompressLimit = d.DecompressLimit := by
  have q : v = _ := q; rw [q]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem same.put (q : fsego.same d v) : same d { v with Out := o } := by have q : v = _ := q; show _ = _; rw [q]
theorem same.lim (q : fsego.same d v) (h : d.DecompressLimit.toInt = 255) : v.DecompressLimit.toInt = 255 := by rw [q.eqs.2.2.2.2.2]; exact h
theorem same.pos (q : fsego.same d v) (h : turned d s o s1 s2 r) (hv : fsego.valid d) (ht : fsego.table d) (hl : (d.actualTableLog.toNat : Int) ≤ 6) : Pos v s (wt o) s1.state s2.state r 64 := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := q.eqs
  have p : pr v = pr d := by unfold pr; rw [e2, e3]
  refine ⟨h.1, ?_, ?_, by rw [e1]; omega, by rw [p, e1]; exact h.2, .inr h.2.used⟩
  · unfold fsego.valid; rw [e1, e2, e3]; exact hv
  · unfold fsego.table; rw [e1, e2, e3, e4, e5]; exact ht
theorem Pos.back (q : fsego.same d v) (p : Pos v s (wt o) s1.state s2.state r k) : turned d s o s1 s2 r := by
  obtain ⟨e1, e2, e3, -⟩ := q.eqs
  have e : pr v = pr d := by unfold pr; rw [e2, e3]
  have := p.at'; rw [e, e1] at this; exact ⟨p.same, this⟩
theorem decoded_back (q : fsego.same d v) (h : Decoded v.actualTableLog.toNat (pr v) (wt s) (wt o)) : decoded d s o := by
  obtain ⟨e1, e2, e3, -⟩ := q.eqs
  have e : pr v = pr d := by unfold pr; rw [e2, e3]
  rw [e, e1] at h; exact h
theorem nothing_back (q : fsego.same d v) (h : nothing v s) : nothing d s := by
  obtain ⟨e1, e2, e3, -⟩ := q.eqs
  have e : pr v = pr d := by unfold pr; rw [e2, e3]
  intro ws hw; have := h ws hw; rw [show (v.norm.data.toList.map (·.toInt)).take v.symbolLen.toNat = pr d from e, e1] at this; exact this
/-- `finished` said no. -/
theorem Pos.not (h : Pos d s out a b r k) {c : Bool} (g : c = true ↔ (64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[a.toNat]!).nbBits.toNat : Int)) (hc : c = false) :
    ¬ ((64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[a.toNat]!).nbBits.toNat : Int)) := fun q => by have := g.2 q; rw [hc] at this; cases this
theorem Pos.load (h : Pos d s out a b r 64) (f : filled r r') (q : ¬ ((64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[a.toNat]!).nbBits.toNat : Int))) :
    Pos d s out a b r' 32 ∧ ¬ ((64 ≤ (r'.bitsRead.toNat : Int) ∧ (r'.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[a.toNat]!).nbBits.toNat : Int)) := ⟨h.fill f, h.still f q⟩
theorem Pos.first (h : Pos d s (wt t) e.state b r 32 ∧ ¬ ((64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[e.state.toNat]!).nbBits.toNat : Int))) (g : stepped e e' r r' d.decTable x)
    (p : t1.data.size = t.data.size + 1) (q : ∀ k : Nat, t1.data[k]! = if k = t.data.size then x else t.data[k]!) (u : ¬ 64 < r'.bitsRead) : Pos d s (wt t1) b e'.state r' 38 := by
  rw [pushed p q]; exact h.1.step (by omega) h.2 g u
theorem Pos.second (h : Pos d s (wt t) e.state b r 38) (n : ¬ ((64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((d.decTable.data[e.state.toNat]!).nbBits.toNat : Int))) (g : stepped e e' r r' d.decTable x)
    (p : t1.data.size = t.data.size + 1) (q : ∀ k : Nat, t1.data[k]! = if k = t.data.size then x else t.data[k]!) (u : ¬ 64 < r'.bitsRead) : Pos d s (wt t1) b e'.state r' 44 := by
  rw [pushed p q]; exact h.step (by omega) n g u
theorem two {l : List Nat} {m n : Nat} : l ++ [m] ++ [n] = l ++ [m, n] := by rw [List.append_assoc]; rfl
/-- The state that gives `x` runs over the end, and `y` is from the other one. -/
theorem Pos.over (u : 64 < r'.bitsRead) (g : stepped e e' r r' v.decTable x) (h : Pos v s (wt t) e.state b r k) (hk : k ≤ 58) (hy : (y.toNat : Int) = ((v.decTable.data[b.toNat]!).symbol.toNat : Int))
    (p1 : t1.data.size = t.data.size + 1) (q1 : ∀ k : Nat, t1.data[k]! = if k = t.data.size then x else t.data[k]!)
    (p2 : t2.data.size = t1.data.size + 1) (q2 : ∀ k : Nat, t2.data[k]! = if k = t1.data.size then y else t1.data[k]!) (q : fsego.same d v) : decoded d s t2 := by
  refine decoded_back q ?_
  rw [pushed p2 q2, pushed p1 q1, two, Int.ofNat.inj hy]; exact h.past g u hk
/-- `finished` said yes. -/
theorem Pos.done (n : True ↔ (64 ≤ (r.bitsRead.toNat : Int) ∧ (r.off.toNat : Int) = 0) ∧ 0 < ((v.decTable.data[a.toNat]!).nbBits.toNat : Int)) (h : Pos v s (wt t) a b r k)
    (p1 : t1.data.size = t.data.size + 1) (q1 : ∀ k : Nat, t1.data[k]! = if k = t.data.size then x else t.data[k]!) (hx : (x.toNat : Int) = ((v.decTable.data[a.toNat]!).symbol.toNat : Int))
    (p2 : t2.data.size = t1.data.size + 1) (q2 : ∀ k : Nat, t2.data[k]! = if k = t1.data.size then y else t1.data[k]!) (hy : (y.toNat : Int) = ((v.decTable.data[b.toNat]!).symbol.toNat : Int)) (q : fsego.same d v) : decoded d s t2 := by
  refine decoded_back q ?_
  rw [pushed p2 q2, pushed p1 q1, two, Int.ofNat.inj hy, Int.ofNat.inj hx]; exact h.end (n.1 trivial)
theorem Pos.limit {lim : Int64} (n : lim ≤ t.len) (h : Pos v s (wt t) a b r k) (l : lim.toInt = 255) (q : fsego.same d v) : nothing d s := by
  have n := Int64.le_iff_toInt_le.1 n; rw [len_int] at n
  exact nothing_back q (h.many (by rw [List.length_map, Array.length_toList]; omega))
theorem below_lim {lim : Int64} (n : ¬ lim ≤ t.len) (l : lim.toInt = 255) : (t.data.size : Int) < 255 := by
  have n : ¬ lim.toInt ≤ t.len.toInt := fun q => n (Int64.le_iff_toInt_le.2 q)
  rw [len_int] at n; omega
theorem measure_last (e : t2.data.size = t1.data.size + 1) (e' : t1.data.size = t.data.size + 1) (h : (t.data.size : Int) < 255) : (1000 - (t2.data.size : Int)).toNat < (1000 - (t.data.size : Int)).toNat := by omega
/-- Between the loops: the first `off` bytes of `tmp` go behind the empty output. -/
theorem slice_ok (h : turning d s t off s1 s2 r) (hs : (t.data.size : Int) = 256) : Int64.toInt 0 ≤ (conv off : Int64).toInt ∧ (conv off : Int64).toInt ≤ t.data.size := by
  have := off_le h; rw [conv8_i]; show (0 : Int) ≤ _ ∧ _; omega
theorem cut_ok (h : turning d s t off s1 s2 r) (e : (t1.data.size : Int) = (conv off : Int64).toInt - Int64.toInt 0) (z : (o.data.size : Int) = 0) : o.data.size + t1.data.size < 9223372036854775808 := by
  have := off_le h; rw [conv8_i, show Int64.toInt 0 = 0 from rfl] at e; omega
theorem cut_lt (h : turning d s t off s1 s2 r) (e : (t1.data.size : Int) = (conv off : Int64).toInt - Int64.toInt 0) (z : (o.data.size : Int) = 0) (p : t2.data.size = o.data.size + t1.data.size) : (t2.data.size : Int) < 255 := by
  have := off_le h; rw [conv8_i, show Int64.toInt 0 = 0 from rfl] at e; omega
theorem cut_turned (h : turning d s t off s1 s2 r) (hs : (t.data.size : Int) = 256) (e : (t1.data.size : Int) = (conv off : Int64).toInt - Int64.toInt 0) (g : ∀ k : Nat, k < t1.data.size → t1.data[k]! = t.data[(Int64.toInt 0).toNat + k]!)
    (z : (o.data.size : Int) = 0) (p : t2.data.size = o.data.size + t1.data.size) (q : ∀ k : Nat, t2.data[k]! = if k < o.data.size then o.data[k]! else t1.data[k - o.data.size]!) : turned d s t2 s1 s2 r := by
  have f := off_le h; rw [conv8_i, show Int64.toInt 0 = 0 from rfl] at e
  have w : wt t2 = (wt t).take off.toNat := by
    refine List.ext_getElem? fun k => ?_
    by_cases c : k < off.toNat
    · have a := q k; rw [ite_eq_right (by omega), show o.data.size = 0 by omega, Nat.sub_zero, g k (by omega), show (Int64.toInt 0).toNat + k = k from Nat.zero_add k] at a
      rw [List.getElem?_take_of_lt c]
      simp [show k < t2.data.size by omega, show k < t.data.size by omega] at a ⊢; rw [a]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
  refine ⟨h.1, ?_⟩
  have := h.2.1; rw [← show wt t2 = _ from w] at this; exact this
theorem unchanged_same : same d { d with Out := o } := rfl
/-- `close` has nothing to complain about. -/
theorem Pos.closed {α : Type} {z : Option α} {Q : Prop} (n : z = none ↔ (r.bitsRead.toNat : Int) ≤ 64) (h : Pos d s out a b r k) (e : ¬ z = none) : Q := absurd (n.2 (Int.ofNat_le.2 h.used)) e
end fsego
