import encgo.encgo_gen
import Bridge.Tac
import Bridge.Context
import Bridge.Slice
import Bridge.Part
import Bridge.Num
import Bridge.SectionFacts
/-! The tables of an encoder in `encodeStream`: what `setBits` and `cState.init` do to them, and what the loop and the decoder then find. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Written Zstd.Written.Ends
open Zstd.Enc (In Table Part)
/-- The table of an encoder, the table that a decoder then has, and the code of sequence `k`. -/
def tb (d : fseEncoder) : Table := ⟨fun c => (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD c 0, fun c => (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD c 0,
  fun c => (d.ct.symbolTT.data.toList.map (·.outBits.toNat)).getD c 0, fun i => (d.ct.stateTable.data.toList.map (·.toNat)).getD i 0⟩
def kp (d : fseEncoder) : Kept := if d.useRLE then .rle d.rleVal.toNat else .fse d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
abbrev cd (p : Zstd.Seq.Part) (sq : Slice seq) (k : Nat) : Nat := match p with | .ll => (sq.data[k]!).llCode.toNat | .ml => (sq.data[k]!).mlCode.toNat | .off => (sq.data[k]!).ofCode.toNat
theorem map_get {α β} [Inhabited α] {a : Array α} {f : α → β} {z : β} (h : f default = z) (c : Nat) : (a.toList.map f).getD c z = f a[c]! := by
  by_cases l : c < a.size
  · simp [List.getD_eq_getElem?_getD, l]
  · simp [List.getD_eq_getElem?_getD, l, h]
theorem tb_bits (d : fseEncoder) (c : Nat) : (tb d).bits c = (d.ct.symbolTT.data[c]!).deltaNbBits.toNat := map_get rfl c
theorem tb_find (d : fseEncoder) (c : Nat) : (tb d).find c = (d.ct.symbolTT.data[c]!).deltaFindState.toInt := map_get rfl c
theorem tb_extra (d : fseEncoder) (c : Nat) : (tb d).extra c = (d.ct.symbolTT.data[c]!).outBits.toNat := map_get rfl c
theorem tb_next (d : fseEncoder) (c : Nat) : (tb d).next c = (d.ct.stateTable.data[c]!).toNat := map_get rfl c
theorem kp_rle {d : fseEncoder} (h : d.useRLE = true) : kp d = .rle d.rleVal.toNat := by unfold kp; rw [if_pos h]
theorem kp_fse {d : fseEncoder} (h : d.useRLE = false) : kp d = .fse d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) := by unfold kp; rw [h]; rfl
theorem suits_suits {t : Int64} {d : fseEncoder} {sq : Slice seq} (s : suits t d sq) : Suits (Zstd.Dec.part t.toInt.toNat) (tb d) (cd (Zstd.Dec.part t.toInt.toNat) sq) sq.data.size (kp d) := s.1
theorem slice_eq {α} [Inhabited α] {a b : Slice α} (l : a.data.size = b.data.size) (h : ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[k]!) : a = b := by
  have e : a.data = b.data := Array.ext l fun i h1 h2 => by have := h i h1; rwa [getElem!_pos a.data i h1, getElem!_pos b.data i h2] at this
  cases a; cases b; cases e; rfl
/-- A copy of all 256 transforms. -/
theorem copy_eq {a b : Slice symbolTransform} (l : (a.data.size : Int) = Int64.toInt 256 - Int64.toInt 0) (z : b.data.size = 256) (h : ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[(Int64.toInt 0).toNat + k]!) : a = b := by
  have n : Int64.toInt 256 = 256 := rfl
  have o : Int64.toInt 0 = 0 := rfl
  refine slice_eq (by omega) fun k hk => (h k hk).trans ?_
  rw [o]; simp
/-- Only the extra bits of the table don't matter, and its states not if it is for one code. -/
theorem suits_of {p : Zstd.Seq.Part} {T T' : Table} {f : Nat → Nat} {n : Nat} {K : Kept} (s : Suits p T f n K) (b : T'.bits = T.bits) (f' : T'.find = T.find) (x : (∃ L c, K = .fse L c) → T'.next = T.next) : Suits p T' f n K := by
  cases s with
  | rle h1 h2 h3 h4 => exact .rle h1 h2 (by rw [b]; exact h3) (by rw [f']; exact h4)
  | fse h1 h2 h3 h4 h5 =>
    have x := x ⟨_, _, rfl⟩
    cases T; cases T'; cases b; cases f'; cases x
    exact .fse h1 h2 h3 h4 h5
variable {t : Int64} {d v e : fseEncoder} {sq : Slice seq}
/-- An encoder in the state `d` can take `e` for its table: it is the same table, and has its extra bits. -/
theorem suits_ext (s : suits t d sq) (x : extended t d e) : suits t e sq := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := s
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := x
  have k : kp e = kp d := by rw [x3]; rfl
  have c1 : e.norm = d.norm := by rw [x3]
  have c2 : e.symbolLen = d.symbolLen := by rw [x3]
  have c3 : e.useRLE = d.useRLE := by rw [x3]
  have c4 : e.actualTableLog = d.actualTableLog := by rw [x3]
  have c5 : e.reUsed = d.reUsed := by rw [x3]
  have c6 : e.preDefined = d.preDefined := by rw [x3]
  refine ⟨?_, by rw [c1]; exact s2, by rw [c2]; exact s3, by rw [c2]; exact s4, by rw [c3, c4]; exact s5, by rw [x5, c4]; exact s6, x6.trans s7, fun h => ⟨?_, x1⟩⟩
  · show Suits _ (tb e) _ _ (kp e)
    rw [k]
    refine suits_of (T := tb d) s1 (funext fun c => ?_) (funext fun c => ?_) fun ⟨L, c, q⟩ => ?_
    · rw [tb_bits, tb_bits, x7]
    · rw [tb_find, tb_find, x7]
    · have r : d.useRLE = false := by
        cases h : d.useRLE with
        | false => rfl
        | true => rw [kp_rle h] at q; cases q
      funext i; rw [tb_next, tb_next, x4 r]
  · rw [c5, c6] at h; rw [c3]; exact (s8 h).1
/-- The list `x` has the extra bits of all codes for `p`, or it is empty, and each code has its own number. -/
def rightList (p : Zstd.Seq.Part) (x : Slice UInt8) : Prop := (x.data.size = 0 ∨ x.data.size = Zstd.Dec.codes p) ∧ ∀ c, c < Zstd.Dec.codes p → ∀ r, Zstd.Dec.row p c = some r → (if x.data.size = 0 then c else (x.data[c]!).toNat) = r.2
theorem knows_lt (s : suits t d sq) {i : Nat} (h : (kp d).Knows i) : (d.useRLE = true ∧ i = d.rleVal.toNat ∨ d.useRLE = false ∧ i < d.symbolLen.toNat) ∧ i < Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) := by
  have s1 := suits_suits s
  obtain ⟨-, s2, s3, s4, -⟩ := s
  cases r : d.useRLE with
  | true =>
    rw [kp_rle r] at s1 h
    cases s1 with
    | rle q => obtain rfl : i = _ := h; exact ⟨.inl ⟨rfl, rfl⟩, q⟩
  | false =>
    rw [kp_fse r] at h
    have h : i < _ := h
    rw [List.length_take, List.length_map, Array.length_toList, s2] at h
    exact ⟨.inr ⟨rfl, by omega⟩, by omega⟩
/-- After `setBits`. -/
theorem after_bits {x : Slice UInt8} (s : suits t d sq) (h1 : d.reUsed = true ∨ d.preDefined = true → equal d v) (h2 : ¬ d.reUsed = true ∧ ¬ d.preDefined = true → otherwise d v ∧ extras d v x)
    (hx : rightList (Zstd.Dec.part t.toInt.toNat) x) : extended t d v := by
  by_cases h : d.reUsed = true ∨ d.preDefined = true
  · obtain rfl : d = v := h1 h
    exact ⟨(s.2.2.2.2.2.2.2 h).2, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨⟨o1, o2, o3⟩, ex⟩ := h2 (not_or.1 h)
    have st : v.ct.stateTable = d.ct.stateTable := by rw [o1]
    have k : kp v = kp d := by rw [o1]; rfl
    have K := fun {i} => knows_lt (i := i) s
    obtain ⟨-, -, -, s4, -⟩ := s
    refine ⟨fun i r hi hr => ?_, fun q => absurd q h, ?_, fun _ => st, by rw [st], o2, o3⟩
    · have hi : (kp d).Knows i := by rw [← k]; exact hi
      obtain ⟨a, b⟩ := K hi
      have c : Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) ≤ 256 := by cases Zstd.Dec.part t.toInt.toNat <;> decide
      show (tb v).extra i = _
      rw [tb_extra, ex i (by omega), if_pos a]
      exact hx.2 i b r hr
    · refine o1.trans ?_
      rw [st]
/-- What `init` needs. `i` is a code of a sequence. -/
theorem before_init (s : suits t d sq) (x : explained t d) {k i : Nat} (hk : k < sq.data.size) (hi : cd (Zstd.Dec.part t.toInt.toNat) sq k = i) :
    lands d.ct.stateTable d.ct.symbolTT.data[i]! ∧ (d.ct.symbolTT.data[i]!).outBits.toNat ≤ (if Zstd.Dec.part t.toInt.toNat = .off then 31 else 16) ∧ (d.actualTableLog.toNat ≤ 9 ∧ d.ct.stateTable.data.size ≤ 512) := by
  have key : (kp d).Knows i ∧ lands d.ct.stateTable d.ct.symbolTT.data[i]! ∧ (d.actualTableLog.toNat ≤ 9 ∧ d.ct.stateTable.data.size ≤ 512) := by
    have s1 := suits_suits s
    obtain ⟨-, s2, s3, s4, s5, s6, s7, s8⟩ := s
    cases r : d.useRLE with
    | true =>
      have z := s5 r
      rw [z] at s6
      rw [kp_rle r] at s1
      cases s1 with
      | rle _ q => exact ⟨by rw [kp_rle r]; exact hi.symm.trans (q k hk), .inl s6, by rw [z]; decide, by rw [s6]; decide⟩
    | false =>
      rw [kp_fse r] at s1
      cases s1 with
      | fse w _ f _ a =>
        obtain ⟨y, z⟩ := a k hk
        rw [hi] at y z
        obtain ⟨f1, f2, f3, f4, -⟩ := f.2 i y z
        have p : 2 ^ d.actualTableLog.toNat ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) w.log.2
        refine ⟨by rw [kp_fse r]; exact y, .inr ?_, w.log.2, by rw [s6]; exact p⟩
        unfold Table.first at f3 f4
        unfold Table.lead at f1 f2 f3 f4
        rw [tb_bits] at f1 f2 f3 f4
        rw [tb_find] at f3 f4
        exact ⟨f1, Nat.le_trans f2 w.log.2, f3, by rw [s6]; exact f4, by rw [s6]; exact p⟩
  obtain ⟨a, b, c⟩ := key
  refine ⟨b, ?_, c⟩
  obtain ⟨y, hy⟩ := row_some (knows_lt s a).2
  have q : (tb d).extra i = y.2 := x i y a hy
  rw [tb_extra] at q
  rw [q]
  have : ∀ p : Zstd.Seq.Part, Zstd.Dec.row p i = some y → y.2 ≤ if p = .off then 31 else 16 := fun p h => by
    cases p
    · exact extra_le (p := .ll) h
    · exact extra_le (p := .ml) h
    · exact extra_le (p := .off) h
  exact this _ hy
/-- After `init`: the encoder has the table `c`, and the state is `st`. -/
theorem after_init {c : cTable} {st : UInt16} {i k : Nat} (s : suits t d sq) (x : extended t d v) (he : e = { v with ct := c }) (b : besides v.ct c) (l : landed v.ct.stateTable c.stateTable v.ct.symbolTT.data[i]! st)
    (hk : k < sq.data.size) (hi : cd (Zstd.Dec.part t.toInt.toNat) sq k = i) : extended t d e ∧ Begins (tb e) i st.toNat (kp e) := by
  have sv := suits_ext s x
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := x
  have tt : e.ct.symbolTT = v.ct.symbolTT := by rw [he, b]
  have ss : e.ct.stateTable = c.stateTable := by rw [he]
  have k' : kp e = kp v := by rw [he]; rfl
  have c3 : v.useRLE = d.useRLE := by rw [x3]
  have ex : explained t e := fun i r a h => by
    have q : (tb v).extra i = r.2 := x1 i r (show (kp v).Knows i by rw [← k']; exact a) h
    show (tb e).extra i = _
    rw [tb_extra, tt, ← tb_extra]; exact q
  have s1 := suits_suits sv
  obtain ⟨-, s2, s3, s4, s5, s6, s7, s8⟩ := sv
  unfold landed at l
  cases r : v.useRLE with
  | true =>
    replace s6 : v.ct.stateTable.data.size = 1 := by rw [s6, s5 r]; rfl
    rw [if_pos s6] at l
    obtain ⟨l1, l2, l3⟩ := l
    refine ⟨⟨ex, fun h => ?_, ?_, fun h => ?_, by rw [ss, l2, ← x5, s6], by rw [tt]; exact x6, by rw [tt]; exact x7⟩, ?_⟩
    · have c5 : v.reUsed = d.reUsed := by rw [x3]
      have c6 : v.preDefined = d.preDefined := by rw [x3]
      rw [← c5, ← c6] at h
      have := (s8 h).1; rw [r] at this; cases this
    · rw [tt]; subst he; rw [b, x3]
    · rw [← c3, r] at h; cases h
    · rw [k', kp_rle r]
      refine ⟨?_, by rw [l1]; rfl⟩
      rw [tb_next, ss, l3]; rfl
  | false =>
    rw [kp_fse r] at s1
    cases s1 with
    | fse w _ f _ a =>
      have n : ¬ v.ct.stateTable.data.size = 1 := by
        rw [s6]; have := Nat.pow_le_pow_right (n := 2) (by decide) w.log.1; omega
      rw [if_neg n] at l
      obtain ⟨l1, l2⟩ := l
      have ev : e = v := by rw [he, b, l1]
      refine ⟨?_, ?_⟩
      · rw [ev]; exact ⟨x1, x2, x3, x4, x5, x6, x7⟩
      · rw [ev, kp_fse r]
        show st.toNat = (tb v).next _
        unfold Table.first Table.lead
        rw [tb_bits, tb_find, l2, l1]; rfl
/-- An encoder for one part, when the loop starts in the state `st`: `d` is what it was before. -/
structure Set' (p : Zstd.Seq.Part) (d e : fseEncoder) (sq : Slice seq) (st : UInt16) : Prop where
  suits : Suits p (tb e) (cd p sq) sq.data.size (kp d)
  explains : Explains p (tb e) (kp d)
  begins : Begins (tb e) (cd p sq (sq.data.size - 1)) st.toNat (kp d)
  size : e.ct.stateTable.data.size = 2 ^ (kp d).log
  log : e.actualTableLog.toNat = (kp d).log
theorem set_of {c : cTable} {st : UInt16} {i : Nat} (s : suits t d sq) (x : extended t d v) (he : e = { v with ct := c }) (b : besides v.ct c) (l : landed v.ct.stateTable c.stateTable v.ct.symbolTT.data[i]! st)
    (hn : 1 ≤ sq.data.size) (hi : cd (Zstd.Dec.part t.toInt.toNat) sq (sq.data.size - 1) = i) : extended t d e ∧ Set' (Zstd.Dec.part t.toInt.toNat) d e sq st := by
  obtain ⟨a, g⟩ := after_init s x he b l (by omega) hi
  have k : kp e = kp d := by rw [a.2.2.1]; rfl
  have se := suits_ext s a
  suffices q : e.actualTableLog.toNat = (kp d).log from ⟨a, k ▸ suits_suits se, k ▸ a.1, by rw [hi]; exact k ▸ g, by rw [se.2.2.2.2.2.1, q], q⟩
  rw [← k]
  cases r : e.useRLE with
  | true => rw [kp_rle r, se.2.2.2.2.1 r]; rfl
  | false => rw [kp_fse r]; rfl
/-- What `encodeSeqs` gets. -/
abbrev gv (sq : Slice seq) (l f m : fseEncoder) : In := ⟨fun | .off => f.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat) | .ml => m.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat) | .ll => l.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat),
  fun | .off => f.ct.symbolTT.data.toList.map (·.deltaFindState.toInt) | .ml => m.ct.symbolTT.data.toList.map (·.deltaFindState.toInt) | .ll => l.ct.symbolTT.data.toList.map (·.deltaFindState.toInt),
  fun | .off => f.ct.symbolTT.data.toList.map (·.outBits.toNat) | .ml => m.ct.symbolTT.data.toList.map (·.outBits.toNat) | .ll => l.ct.symbolTT.data.toList.map (·.outBits.toNat),
  fun | .off => f.ct.stateTable.data.toList.map (·.toNat) | .ml => m.ct.stateTable.data.toList.map (·.toNat) | .ll => l.ct.stateTable.data.toList.map (·.toNat),
  fun | .off => sq.data.toList.map (·.offset.toNat) | .ml => sq.data.toList.map (·.matchLen.toNat) | .ll => sq.data.toList.map (·.litLen.toNat),
  fun | .off => sq.data.toList.map (·.ofCode.toNat) | .ml => sq.data.toList.map (·.mlCode.toNat) | .ll => sq.data.toList.map (·.llCode.toNat)⟩
abbrev st3 (l f m : UInt16) : Part → Nat | .off => f.toNat | .ml => m.toNat | .ll => l.toNat
abbrev k3 (l f m : fseEncoder) : Zstd.Seq.Part → Kept | .ll => kp l | .off => kp f | .ml => kp m
variable {l f m l1 f1 m1 : fseEncoder} {a b c a' b' c' : UInt16} {s1 : Int64}
theorem gv_code (p : Part) : (fun j => ((gv sq l f m).seq 0 j).code p) = cd p.dec sq := by
  funext j
  cases p
  · exact (map_get rfl _).trans (by rw [Nat.zero_add]; rfl)
  · exact (map_get rfl _).trans (by rw [Nat.zero_add]; rfl)
  · exact (map_get rfl _).trans (by rw [Nat.zero_add]; rfl)
section
variable (L : Set' .ll l l1 sq a) (F : Set' .off f f1 sq b) (M : Set' .ml m m1 sq c)
include L F M
theorem all_set (h : 1 ≤ sq.data.size) : (∀ p : Part, Suits p.dec ((gv sq l1 f1 m1).table p) (fun j => ((gv sq l1 f1 m1).seq 0 j).code p) (sq.data.size - 1 + 1) (k3 l f m p.dec)) ∧
    (∀ p : Part, Explains p.dec ((gv sq l1 f1 m1).table p) (k3 l f m p.dec)) ∧
    ∀ p : Part, Begins ((gv sq l1 f1 m1).table p) (((gv sq l1 f1 m1).seq 0 (sq.data.size - 1)).code p) (st3 a b c p) (k3 l f m p.dec) := by
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [gv_code, Nat.sub_add_cancel h]
    cases p
    · exact F.suits
    · exact M.suits
    · exact L.suits
  · cases p
    · exact F.explains
    · exact M.explains
    · exact L.explains
  · rw [congrFun (gv_code (sq := sq) (l := l1) (f := f1) (m := m1) p) (sq.data.size - 1)]
    cases p
    · exact F.begins
    · exact M.begins
    · exact L.begins
theorem fits_nat (h : 1 ≤ sq.data.size) : (gv sq l1 f1 m1).Fits 0 (sq.data.size - 1) (st3 a b c) := by
  obtain ⟨u, v, w⟩ := all_set L F M h
  refine Ends.fits (k := k3 l f m) u v w fun p => ?_
  cases p
  · exact (by simp : (List.map _ _).length = _).trans F.size
  · exact (by simp : (List.map _ _).length = _).trans M.size
  · exact (by simp : (List.map _ _).length = _).trans L.size
theorem fits_stream (h : 1 ≤ sq.data.size) (hs : s1.toInt = (sq.data.size : Int) - 2) : fits sq (-1) s1 f1.ct.symbolTT m1.ct.symbolTT l1.ct.symbolTT f1.ct.stateTable m1.ct.stateTable l1.ct.stateTable b c a := by
  have q : (s1.toInt - Int64.toInt (-1)).toNat = sq.data.size - 1 := by rw [hs, show Int64.toInt (-1) = -1 from rfl]; omega
  unfold encgo.fits; rw [q]
  exact fits_nat L F M h
end
/-! The bit writer. -/
abbrev bw (b : bitWriter) : Bits := ⟨b.bitContainer.toNat, b.nBits.toNat, nb b.out⟩
theorem size_added {b c : bitWriter} {v : UInt32} {n : UInt8} (h : added32 b c v n) : c.nBits.toNat = b.nBits.toNat + n.toNat ∧ c.out.data.size = b.out.data.size :=
  ⟨h.2.1, by have := congrArg List.length h.1; rwa [nb_len, nb_len] at this⟩
theorem size_eq {a b : Slice UInt8} (h : encgo.eq a b) : a.data.size = b.data.size := by rw [show a = b from h]
theorem size_moved {b c : bitWriter} (h : moved b c) : c.out.data.size ≤ b.out.data.size + b.nBits.toNat := by
  obtain ⟨l, h1, -, h3, -⟩ := h
  have := congrArg List.length h1; rw [List.length_append, nb_len, nb_len] at this
  dsimp only at h3; omega
theorem size_flushed {b c : bitWriter} {v : UInt16} {n : UInt8} (h : flushed b c v n) : c.out.data.size ≤ b.out.data.size + b.nBits.toNat + n.toNat := by
  obtain ⟨w, ⟨x, y, ⟨l, p1, -, p3, -⟩, ⟨q1, q2, -⟩, ⟨l', r1, -, r3, -⟩⟩, rfl⟩ := h
  have e1 := congrArg List.length p1; have e2 := congrArg List.length r1; have e3 := congrArg List.length q1
  rw [List.length_append, nb_len] at e1 e2; dsimp only at p3 q2 r3 e1 e2 e3; omega
variable {o1 o2 : Slice UInt8} {w w2 : bitState} {s2 : Slice UInt16}
/-- The bits and the bytes behind the loop. -/
theorem after_loop (hs : s1.toInt = (sq.data.size : Int) - 2) (h : 1 ≤ sq.data.size) (fi : fits sq (-1) s1 f1.ct.symbolTT m1.ct.symbolTT l1.ct.symbolTT f1.ct.stateTable m1.ct.stateTable l1.ct.stateTable b c a)
    (W : wrote sq (-1) s1 f1.ct.symbolTT m1.ct.symbolTT l1.ct.symbolTT f1.ct.stateTable m1.ct.stateTable l1.ct.stateTable b c a o1 w b' c' a' o2 w2) (few' : w.c.toNat < 2 ^ w.nb.toNat) (nb' : w.nb.toNat ≤ 31) :
    w2.nb.toNat ≤ 31 ∧ w2.c.toNat < 2 ^ w2.nb.toNat ∧ 8 * w2.pos.toInt.toNat ≤ 8 * w.pos.toInt.toNat + 31 + 89 * sq.data.size := by
  have q : (s1.toInt - Int64.toInt (-1)).toNat = sq.data.size - 1 := by rw [hs, show Int64.toInt (-1) = -1 from rfl]; omega
  unfold encgo.fits at fi; unfold encgo.wrote at W; rw [q] at fi W
  have len := W.len; have few := W.few few'; have p := W.pos.1
  have B := seqs_len (b := ⟨w.c.toNat, w.nb.toNat⟩) fi
  refine ⟨?_, few, ?_⟩
  · rcases len.2 with x | x
    · dsimp only at x; omega
    · have l1 := len.1
      rw [x] at l1
      have l1 : w.nb.toNat = 8 * (w2.pos.toInt.toNat - w.pos.toInt.toNat) + w2.nb.toNat := l1
      omega
  · have l1 := len.1
    have B : _ ≤ w.nb.toNat + 89 * (sq.data.size - 1) := Nat.le_trans (Nat.le_of_eq l1.symm) B
    dsimp only at B p; omega
theorem conv_small {x : UInt64} (h : x.toNat ≤ 31) : (conv x : UInt8).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; omega
theorem said_stream {o x out : Slice UInt8} {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : bitWriter} {s : seq} {lb fb mb : symbolTransform} (L : Set' .ll l l1 sq a) (F : Set' .off f f1 sq b) (M : Set' .ml m m1 sq c)
    (h : 1 ≤ sq.data.size) (hs : s1.toInt = (sq.data.size : Int) - 2) (nm : named sq) (es : s = sq.data[sq.data.size - 1]!)
    (el : lb = l1.ct.symbolTT.data[s.llCode.toNat]!) (ef : fb = f1.ct.symbolTT.data[s.ofCode.toNat]!) (em : mb = m1.ct.symbolTT.data[s.mlCode.toNat]!)
    (z1 : encgo.eq r0.out o) (z2 : (r0.bitContainer.toNat : Int) = 0) (z3 : (r0.nBits.toNat : Int) = 0) (d1 : moved r0 r1) (d2 : added32 r1 r2 s.litLen lb.outBits) (d3 : added32 r2 r3 s.matchLen mb.outBits)
    (d4 : moved r3 r4) (d5 : added32 r4 r5 s.offset fb.outBits) (d6 : moved r5 r6) (few' : clean r6) (nb' : (r6.nBits.toNat : Int) ≤ 31) (st : start r6.out o1)
    (W : wrote sq (-1) s1 f1.ct.symbolTT m1.ct.symbolTT l1.ct.symbolTT f1.ct.stateTable m1.ct.stateTable l1.ct.stateTable b c a o1 ⟨r6.bitContainer, conv r6.nBits, r6.out.len⟩ b' c' a' o2 w2)
    (ew : r7 = ⟨w2.c, conv w2.nb, x⟩) (nb2 : w2.nb.toNat ≤ 31) (x0 : 0 ≤ w2.pos.toInt) (x1 : w2.pos.toInt ≤ o2.data.size) (x2 : (x.data.size : Int) = w2.pos.toInt - Int64.toInt 0) (x3 : ∀ k : Nat, k < x.data.size → x.data[k]! = o2.data[(Int64.toInt 0).toNat + k]!)
    (f8 : flushed r7 r8 c' m1.actualTableLog) (f9 : flushed r8 r9 b' f1.actualTableLog) (f10 : flushed r9 r10 a' l1.actualTableLog) (cl : closed r10 out) : said o out sq l f m := by
  have q : (s1.toInt - Int64.toInt (-1)).toNat = sq.data.size - 1 := by rw [hs, show Int64.toInt (-1) = -1 from rfl]; omega
  obtain ⟨u, v, g⟩ := all_set L F M h
  obtain ⟨y8, f8, rfl⟩ := f8
  obtain ⟨y9, f9, rfl⟩ := f9
  obtain ⟨y10, f10, rfl⟩ := f10
  have ex : ∀ (p : Part), ((gv sq l1 f1 m1).table p).extra (((gv sq l1 f1 m1).seq 0 (sq.data.size - 1)).code p) = (match p with | .ll => lb | .off => fb | .ml => mb).outBits.toNat := fun p => by
    rw [congrFun (gv_code (sq := sq) (l := l1) (f := f1) (m := m1) p) (sq.data.size - 1)]
    cases p
    · rw [ef, es]; exact map_get rfl _
    · rw [em, es]; exact map_get rfl _
    · rw [el, es]; exact map_get rfl _
  have vl : ∀ (p : Part), ((gv sq l1 f1 m1).seq 0 (sq.data.size - 1)).val p = (match p with | .ll => s.litLen | .off => s.offset | .ml => s.matchLen).toNat := fun p => by
    rw [es]
    cases p <;> exact (map_get rfl _).trans (by rw [Nat.zero_add])
  have H : Holds (nb o) (bw r6) (opening (gv sq l1 f1 m1).table ((gv sq l1 f1 m1).seq 0 (sq.data.size - 1))) := by
    refine opens _ _ (w0 := bw r0) (w1 := bw r1) (w2 := bw r2) (w3 := bw r3) (w4 := bw r4) (w5 := bw r5) ?_ d1 ?_ ?_ d4 ?_ d6
    · unfold bw; rw [show r0.out = o from z1, show r0.bitContainer.toNat = 0 by omega, show r0.nBits.toNat = 0 by omega]
    · rw [ex, vl]; exact d2
    · rw [ex, vl]; exact d3
    · rw [ex, vl]; exact d5
  have wx : nb x = (nb o2).take w2.pos.toInt.toNat := by
    have := nb_part (s := 0) (e := w2.pos.toInt.toNat) (a := x) (src := o2) (by rw [x2]; show _ = (_ : Int) - 0; have : Int64.toInt 0 = 0 := rfl; omega) (by omega) x3
    rwa [List.drop_zero, Nat.sub_zero] at this
  have wn : (conv r6.nBits : UInt64).toNat = r6.nBits.toNat := conv8_64 _
  have ln : (r6.out.len).toInt.toNat = (nb r6.out).length := by rw [len_int, nb_len]; omega
  unfold encgo.wrote at W; rw [q] at W
  have W : (gv sq l1 f1 m1).Wrote 0 (sq.data.size - 1) (st3 a b c) (nb o1) ⟨r6.bitContainer.toNat, r6.nBits.toNat, (nb r6.out).length⟩ (st3 a' b' c') (nb o2) ⟨w2.c.toNat, w2.nb.toNat, w2.pos.toInt.toNat⟩ := by
    rw [← ln]; rw [← wn]; exact W
  have st : (nb o1).take (nb r6.out).length = nb r6.out := by
    have st : o1.data.toList.take r6.out.data.size = r6.out.data.toList := st
    rw [nb_len, nb, ← List.map_take, st]
  rw [ew] at f8
  dsimp only at f8
  rw [conv_small nb2, show x.data.toList.map (·.toNat) = _ from wx, M.log] at f8
  rw [F.log] at f9
  rw [L.log] at f10
  have num : ∀ j (h : j < (sq.data.toList.map fun s : seq => (⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩ : Num)).length) (p : Part),
      (if p = .ml then ((gv sq l1 f1 m1).seq 0 j).val p + 3 else ((gv sq l1 f1 m1).seq 0 j).val p) = Num.at' (sq.data.toList.map fun s : seq => (⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩ : Num))[j] p.dec ∧
      Names p.dec (((gv sq l1 f1 m1).seq 0 j).code p) (Num.at' (sq.data.toList.map fun s : seq => (⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩ : Num))[j] p.dec) := by
    intro j hj p
    have hj : j < sq.data.size := by simpa using hj
    obtain ⟨n1, n2, n3⟩ := nm j hj
    rw [congrFun (gv_code (sq := sq) (l := l1) (f := f1) (m := m1) p) j]
    have vl : ∀ (p : Part), ((gv sq l1 f1 m1).seq 0 j).val p = (match p with | .ll => (sq.data[j]!).litLen | .off => (sq.data[j]!).offset | .ml => (sq.data[j]!).matchLen).toNat := fun p => by
      cases p <;> exact (map_get rfl _).trans (by rw [Nat.zero_add])
    rw [vl]
    have g : sq.data[j]! = sq.data[j] := getElem!_pos ..
    simp only [List.getElem_map, Array.getElem_toList, ← g]
    cases p
    · exact ⟨rfl, n3⟩
    · exact ⟨rfl, n2⟩
    · exact ⟨rfl, n1⟩
  obtain ⟨stream, e1, -, e3⟩ := says (k := k3 l f m) (n := sq.data.size - 1) (by simp; omega) num u v g H (by show r6.nBits.toNat < 64; omega) st W f8 f9 f10 cl
  exact ⟨stream, e1, e3⟩
/-! The numbers of `encodeStream`. -/
theorem conv8_n (x : UInt8) : (conv x : Int64).toInt.toNat = x.toNat := by rw [conv8_i]; omega
theorem last_idx (h : (1 : Int) ≤ sq.data.size) (h2 : (sq.data.size : Int) ≤ 65535) : (sq.len - 1).toInt = (sq.data.size : Int) - 1 ∧ (sq.len - 1).toInt.toNat = sq.data.size - 1 ∧ (sq.len - 1 - 1).toInt = (sq.data.size : Int) - 2 := by
  have l := len_int sq
  have o : Int64.toInt 1 = 1 := rfl
  have e : (sq.len - 1).toInt = (sq.data.size : Int) - 1 := by rw [sub_ok (by omega)]; omega
  exact ⟨e, by omega, by rw [sub_ok (by omega)]; omega⟩
theorem ll_right {x : Slice UInt8} (h : ∀ k : Nat, k < x.data.size → x.data[k]! = llBitsTable.data[(Int64.toInt 0).toNat + k]!) (l : (x.data.size : Int) = Int64.toInt llBitsTable.len - Int64.toInt 0) : rightList (Zstd.Dec.part (Int64.toInt 0).toNat) x := by
  show rightList .ll x
  have z : llBitsTable.data.size = 36 := by decide
  have o : Int64.toInt 0 = 0 := rfl
  have e : x = llBitsTable := slice_eq (by rw [len_int] at l; omega) fun k hk => (h k hk).trans (by rw [o]; simp)
  subst e
  refine ⟨.inr z, fun c hc r hr => ?_⟩
  rw [if_neg (by omega)]
  have : ∀ c < 36, ((Zstd.Dec.row .ll c).all fun r => decide ((llBitsTable.data[c]!).toNat = r.2)) = true := by decide
  have := this c hc; rw [hr] at this; exact of_decide_eq_true this
theorem ml_right {x : Slice UInt8} (h : ∀ k : Nat, k < x.data.size → x.data[k]! = mlBitsTable.data[(Int64.toInt 0).toNat + k]!) (l : (x.data.size : Int) = Int64.toInt mlBitsTable.len - Int64.toInt 0) : rightList (Zstd.Dec.part (Int64.toInt 2).toNat) x := by
  show rightList .ml x
  have z : mlBitsTable.data.size = 53 := by decide
  have o : Int64.toInt 0 = 0 := rfl
  have e : x = mlBitsTable := slice_eq (by rw [len_int] at l; omega) fun k hk => (h k hk).trans (by rw [o]; simp)
  subst e
  refine ⟨.inr z, fun c hc r hr => ?_⟩
  rw [if_neg (by omega)]
  have : ∀ c < 53, ((Zstd.Dec.row .ml c).all fun r => decide ((mlBitsTable.data[c]!).toNat = r.2)) = true := by decide
  have := this c hc; rw [hr] at this; exact of_decide_eq_true this
theorem of_right : rightList (Zstd.Dec.part (Int64.toInt 1).toNat) default := by
  show rightList .off default
  refine ⟨.inl rfl, fun c hc r hr => ?_⟩
  rw [if_pos (show (default : Slice UInt8).data.size = 0 from rfl)]
  have : ∀ c < 31, ((Zstd.Dec.row .off c).all fun r => decide (c = r.2)) = true := by decide
  have := this c hc; rw [hr] at this; exact of_decide_eq_true this
/-- What `setBits` needs. -/
theorem bits_need {x : Slice UInt8} (s : suits t d sq) (r : rightList (Zstd.Dec.part t.toInt.toNat) x) : (d.ct.symbolTT.data.size : Int) = 256 ∧ 1 ≤ (d.symbolLen.toNat : Int) ∧ (d.symbolLen.toNat : Int) ≤ 256 ∧
    ((x.data.size : Int) = 0 ∨ (d.symbolLen.toNat : Int) ≤ x.data.size ∧ (¬ d.useRLE = true ∨ (d.rleVal.toNat : Int) < x.data.size)) := by
  have k := fun h : d.useRLE = true => (knows_lt (i := d.rleVal.toNat) s (by rw [kp_rle h]; exact rfl)).2
  obtain ⟨-, s2, s3, s4, s5, s6, s7, -⟩ := s
  have c : Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) ≤ 256 := by cases Zstd.Dec.part t.toInt.toNat <;> decide
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases r.1 with q | q
  · left; omega
  · right; refine ⟨by omega, ?_⟩
    cases h : d.useRLE with
    | false => left; decide
    | true => right; have := k h; omega
/-- One part between `setBits` and `init`: `a` is the copy of its transforms, and `i` the code of the last sequence. -/
structure Ready (v : fseEncoder) (a : Slice symbolTransform) (i lim : Nat) : Prop where
  lands : lands v.ct.stateTable a.data[i]!
  extra : ((a.data[i]!).outBits.toNat : Int) ≤ lim
theorem sizes_of (s : suits t d sq) (x : extended t d v) (hn : (1 : Int) ≤ sq.data.size) : (v.ct.symbolTT.data.size : Int) = 256 ∧ (v.actualTableLog.toNat : Int) ≤ 9 := by
  have sv := suits_ext s x
  obtain ⟨-, -, b, -⟩ := before_init sv x.1 (k := sq.data.size - 1) (by omega) rfl
  exact ⟨by have := sv.2.2.2.2.2.2.1; omega, by omega⟩
variable {A : Slice symbolTransform} {i lim : Nat} {c : cTable} {st : UInt16}
theorem part_ready (s : suits t d sq) (x : extended t d v) (h : ∀ k : Nat, k < A.data.size → A.data[k]! = v.ct.symbolTT.data[(Int64.toInt 0).toNat + k]!) (l : (A.data.size : Int) = Int64.toInt 256 - Int64.toInt 0)
    (hn : (1 : Int) ≤ sq.data.size) (hi : cd (Zstd.Dec.part t.toInt.toNat) sq (sq.data.size - 1) = i) (hl : (if Zstd.Dec.part t.toInt.toNat = .off then 31 else 16) = lim) : Ready v A i lim := by
  obtain rfl := copy_eq l (by have := (sizes_of s x hn).1; omega) h
  obtain ⟨a, b, -⟩ := before_init (suits_ext s x) x.1 (k := sq.data.size - 1) (by omega) hi
  exact ⟨a, hl ▸ Int.ofNat_le.2 b⟩
/-- `set_of`, for what `vcgen` has. -/
theorem set_int (s : suits t d sq) (x : extended t d v) (h : ∀ k : Nat, k < A.data.size → A.data[k]! = v.ct.symbolTT.data[(Int64.toInt 0).toNat + k]!) (l : (A.data.size : Int) = Int64.toInt 256 - Int64.toInt 0)
    (b : besides v.ct c) (la : landed v.ct.stateTable c.stateTable A.data[i]! st) (hn : (1 : Int) ≤ sq.data.size) (hi : cd (Zstd.Dec.part t.toInt.toNat) sq (sq.data.size - 1) = i) :
    extended t d { v with ct := c } ∧ Set' (Zstd.Dec.part t.toInt.toNat) d { v with ct := c } sq st ∧ A = ({ v with ct := c } : fseEncoder).ct.symbolTT ∧ (c.stateTable.data.size : Int) ≤ 512 := by
  obtain rfl := copy_eq l (by have := (sizes_of s x hn).1; omega) h
  obtain ⟨p, q⟩ := set_of s x rfl b la (by omega) hi
  refine ⟨p, q, by dsimp only; rw [b], ?_⟩
  have z := (before_init (suits_ext s p) p.1 (k := sq.data.size - 1) (by omega) rfl).2.2.2
  exact Int.ofNat_le.2 z
theorem clean_zero {b : bitWriter} (h : (b.bitContainer.toNat : Int) = 0) (n : (b.nBits.toNat : Int) = 0) : clean b := by
  have h : b.bitContainer.toNat = 0 := by omega
  have n : b.nBits.toNat = 0 := by omega
  unfold clean; rw [h, n]; decide
theorem few_of {b : bitWriter} {p : Int64} (h : clean b) : few ⟨b.bitContainer, conv b.nBits, p⟩ := by
  show _ < 2 ^ (conv b.nBits : UInt64).toNat; rw [conv8_64]; exact h.2
theorem nb_of {b : bitWriter} (h : (b.nBits.toNat : Int) ≤ 31) : ((conv b.nBits : UInt64).toNat : Int) ≤ 37 := by rw [conv8_64]; omega
/-- What is behind the loop. -/
theorem loop_end {c : UInt16} {b0 : bitWriter} {A B C : Slice symbolTransform} (L : Set' .ll l l1 sq a) (F : Set' .off f f1 sq b) (M : Set' .ml m m1 sq c) (hA : A = f1.ct.symbolTT) (hB : B = m1.ct.symbolTT) (hC : C = l1.ct.symbolTT)
    (hn : (1 : Int) ≤ sq.data.size) (hs : s1.toInt = (sq.data.size : Int) - 2) (W : wrote sq (-1) s1 A B C f1.ct.stateTable m1.ct.stateTable l1.ct.stateTable b c a o1 ⟨b0.bitContainer, conv b0.nBits, b0.out.len⟩ b' c' a' o2 w2)
    (few' : clean b0) (nb' : (b0.nBits.toNat : Int) ≤ 31) :
    w2.nb.toNat ≤ 31 ∧ ((conv w2.nb : UInt8).toNat : Int) ≤ 31 ∧ (∀ x, clean ⟨w2.c, conv w2.nb, x⟩) ∧ 8 * w2.pos.toInt ≤ 8 * b0.out.data.size + 31 + 89 * sq.data.size := by
  subst hA; subst hB; subst hC
  have fw : few (⟨b0.bitContainer, conv b0.nBits, b0.out.len⟩ : bitState) := few_of few'
  obtain ⟨p, q, r⟩ := after_loop hs (by omega) (fits_stream L F M (by omega) hs) W fw (by dsimp only; rw [conv8_64]; omega)
  have e := conv_small p
  refine ⟨p, by rw [e]; omega, fun x => ⟨by dsimp only; rw [e]; omega, by dsimp only; rw [e]; exact q⟩, ?_⟩
  dsimp only at r
  rw [len_int] at r; omega
theorem fits_int {c : UInt16} {A B C : Slice symbolTransform} (L : Set' .ll l l1 sq a) (F : Set' .off f f1 sq b) (M : Set' .ml m m1 sq c) (hA : A = f1.ct.symbolTT) (hB : B = m1.ct.symbolTT) (hC : C = l1.ct.symbolTT)
    (hn : (1 : Int) ≤ sq.data.size) (hs : s1.toInt = (sq.data.size : Int) - 2) : fits sq (-1) s1 A B C f1.ct.stateTable m1.ct.stateTable l1.ct.stateTable b c a := by
  subst hA; subst hB; subst hC; exact fits_stream L F M (by omega) hs

/-- `said_stream`, for what `vcgen` has. -/
theorem said_int {c : UInt16} {o x out : Slice UInt8} {r0 r1 r2 r3 r4 r5 r6 r8 r9 r10 : bitWriter} {A B C : Slice symbolTransform} (L : Set' .ll l l1 sq a) (F : Set' .off f f1 sq b) (M : Set' .ml m m1 sq c)
    (hA : A = f1.ct.symbolTT) (hB : B = m1.ct.symbolTT) (hC : C = l1.ct.symbolTT) (h : (1 : Int) ≤ sq.data.size) (hs : s1.toInt = (sq.data.size : Int) - 2) (nm : named sq)
    (z1 : encgo.eq r0.out o) (z2 : (r0.bitContainer.toNat : Int) = 0) (z3 : (r0.nBits.toNat : Int) = 0) (d1 : moved r0 r1)
    (d2 : added32 r1 r2 (sq.data[sq.data.size - 1]!).litLen (C.data[(sq.data[sq.data.size - 1]!).llCode.toNat]!).outBits) (d3 : added32 r2 r3 (sq.data[sq.data.size - 1]!).matchLen (B.data[(sq.data[sq.data.size - 1]!).mlCode.toNat]!).outBits)
    (d4 : moved r3 r4) (d5 : added32 r4 r5 (sq.data[sq.data.size - 1]!).offset (A.data[(sq.data[sq.data.size - 1]!).ofCode.toNat]!).outBits) (d6 : moved r5 r6) (few' : clean r6) (nb' : (r6.nBits.toNat : Int) ≤ 31) (st : start r6.out o1)
    (W : wrote sq (-1) s1 A B C f1.ct.stateTable m1.ct.stateTable l1.ct.stateTable b c a o1 ⟨r6.bitContainer, conv r6.nBits, r6.out.len⟩ b' c' a' o2 w2)
    (nb2 : w2.nb.toNat ≤ 31) (f8 : flushed ⟨w2.c, conv w2.nb, x⟩ r8 c' m1.actualTableLog) (f9 : flushed r8 r9 b' f1.actualTableLog) (f10 : flushed r9 r10 a' l1.actualTableLog) (cl : closed r10 out)
    (x3 : ∀ k : Nat, k < x.data.size → x.data[k]! = o2.data[(Int64.toInt 0).toNat + k]!) (x2 : (x.data.size : Int) = w2.pos.toInt - Int64.toInt 0) (x0 : 0 ≤ w2.pos.toInt) (x1 : w2.pos.toInt ≤ o2.data.size) : said o out sq l f m := by
  subst hA; subst hB; subst hC
  exact said_stream L F M (by omega) hs nm rfl rfl rfl rfl z1 z2 z3 d1 d2 d3 d4 d5 d6 few' nb' st W rfl nb2 x0 x1 x2 x3 f8 f9 f10 cl

open Lean Elab Tactic Meta in
/-- What each step of the bit writer that the context has does to the numbers. -/
elab "z_sizes" : tactic => do
  let ps ← withMainContext do
    let mut ps := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let f := (← instantiateMVars d.type).getAppFn.constName?
      for (w, l) in [(``encgo.eq, ``size_eq), (``encgo.moved, ``size_moved), (``encgo.added32, ``size_added), (``encgo.flushed, ``size_flushed)] do
        if f == some w then ps := ps.push (← mkAppM l #[d.toExpr])
    return ps
  for p in ps do liftMetaTactic fun g => do
    let (_, g) ← (← g.assert `sz (← inferType p) p).intro1
    return [g]
end encgo
