import encgo.cuts
/-! What the loop over the parts of a block has. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Seq Zstd.Written
set_option linter.unusedVariables false
namespace encgo
section
variable {sp sp0 sp1 : blockSplit} {sq sq0 s0 s1 s2 part part1 : Slice seq} {org lits ol ll o r r1 a : Slice UInt8} {i s m n k first : Int64} {p c q c2 d2 : Slice UInt32}
/-! ### Slices as lists -/
/-- `a` is `b[x:y]`. -/
theorem list_slice {α} [Inhabited α] {a b : Slice α} {x y : Int64} {u v : Nat} (z : (a.data.size : Int) = y.toInt - x.toInt) (g : ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[x.toInt.toNat + k]!) (hx : x.toInt = u) (hy : y.toInt = u + v) (h : u + v ≤ b.data.size) :
    a.data.toList = (b.data.toList.drop u).take v := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  simp only [Array.length_toList] at h1
  have g := g k h1
  rw [getElem!_pos a.data k h1, getElem!_pos b.data _ (by omega)] at g
  simp only [Array.getElem_toList, List.getElem_take, List.getElem_drop, g]
  congr 1; omega
theorem nb_slice {a b : Slice UInt8} {x y : Int64} {u v : Nat} (z : (a.data.size : Int) = y.toInt - x.toInt) (g : ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[x.toInt.toNat + k]!) (hx : x.toInt = u) (hy : y.toInt = u + v) (h : u + v ≤ b.data.size) :
    nb a = ((nb b).drop u).take v := by
  show a.data.toList.map _ = _; rw [list_slice z g hx hy h, List.map_take, List.map_drop]
/-! ### The next part -/
abbrev sizes (q : blockPart) : Nat × Nat × Nat := (q.lits.toInt.toNat, q.seqs.toInt.toNat, q.size.toInt.toNat)
/-- What a part has, if `s`, `m` and `n` are in front of it. -/
structure Has (sp : blockSplit) (i : Nat) (org lits : Slice UInt8) (sq : Slice seq) (s m n j k t : Nat) : Prop where
  fseq : s + k ≤ sq.data.size
  flit : m + j ≤ lits.data.size
  fsize : n + t ≤ org.data.size
  makes : t = j + ((((nums sq).drop s).take k).map (·.ml)).sum
  uses : ((((nums sq).drop s).take k).map (·.ll)).sum ≤ j
  more : i + 1 < sp.parts.data.size → 1 ≤ k ∧ ((((nums sq).drop s).take k).map (·.ll)).sum = j ∧ Parted ((sp.parts.data.toList.drop (i + 1)).map sizes) ((nums sq).drop (s + k)) (lits.data.size - (m + j)) (org.data.size - (n + t))
  last : i + 1 = sp.parts.data.size → s + k = sq.data.size ∧ m + j = lits.data.size ∧ n + t = org.data.size
theorem has_of (L : leftover sp i org lits sq s m n) (h0 : 0 ≤ i.toInt) (hi : i.toInt < (sp.parts.data.size : Int)) : ∃ s' m' n' j k t : Nat, s.toInt = s' ∧ m.toInt = m' ∧ n.toInt = n' ∧
    (sp.parts.data[i.toInt.toNat]!).lits.toInt = j ∧ (sp.parts.data[i.toInt.toNat]!).seqs.toInt = k ∧ (sp.parts.data[i.toInt.toNat]!).size.toInt = t ∧ Has sp i.toInt.toNat org lits sq s' m' n' j k t := by
  obtain ⟨P, all, s0, s1, m0, m1, n0, n1⟩ := L
  have hk : i.toInt.toNat < sp.parts.data.size := by omega
  have pos := all _ (Array.getElem_mem_toList hk)
  rw [← getElem!_pos sp.parts.data _ hk] at pos
  have P : Parted ((sp.parts.data.toList.drop i.toInt.toNat).map sizes) ((nums sq).drop s.toInt.toNat) (lits.data.size - m.toInt.toNat) (org.data.size - n.toInt.toNat) := P
  rw [List.drop_eq_getElem_cons (by simpa using hk), List.map_cons, Array.getElem_toList, ← getElem!_pos sp.parts.data _ hk] at P
  generalize hq : sp.parts.data[i.toInt.toNat]! = q at P pos ⊢
  have len : ((nums sq).drop s.toInt.toNat).length = sq.data.size - s.toInt.toNat := by simp
  refine ⟨s.toInt.toNat, m.toInt.toNat, n.toInt.toNat, q.lits.toInt.toNat, q.seqs.toInt.toNat, q.size.toInt.toNat, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have rl : ((sp.parts.data.toList.drop (i.toInt.toNat + 1)).map sizes).length = sp.parts.data.size - (i.toInt.toNat + 1) := by simp
  rcases hr : (sp.parts.data.toList.drop (i.toInt.toNat + 1)).map sizes with _ | ⟨y, ys⟩
  · rw [hr] at P rl
    obtain ⟨e, h1, h2⟩ := P
    have e1 : q.lits.toInt.toNat = _ := congrArg (·.1) e; have e2 : q.seqs.toInt.toNat = _ := congrArg (·.2.1) e; have e3 : q.size.toInt.toNat = _ := congrArg (·.2.2) e
    dsimp only at e1 e2 e3
    have w : ((nums sq).drop s.toInt.toNat).take q.seqs.toInt.toNat = (nums sq).drop s.toInt.toNat := List.take_of_length_le (by omega)
    simp only [List.length_nil] at rl
    exact ⟨by omega, by omega, by omega, by rw [w]; omega, by rw [w]; omega, fun h => by omega, fun _ => by omega⟩
  · rw [hr] at P rl
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := P
    dsimp only [sizes] at h1 h2 h3 h4 h5 h6 h7
    simp only [List.length_cons] at rl
    refine ⟨by omega, by omega, by omega, h4, by omega, fun _ => ⟨h1, h3.symm, ?_⟩, fun h => by omega⟩
    rw [hr, ← List.drop_drop, Nat.sub_add_eq, Nat.sub_add_eq]; exact h7
/-- `leftover` for the next turn. -/
theorem leftover_next {s' m' n' i' : Int64} {u v w j k t : Nat} (L : leftover sp i org lits sq s m n) (H : Has sp i.toInt.toNat org lits sq u v w j k t) (h : i.toInt.toNat + 1 < sp.parts.data.size) (hi : i'.toInt.toNat = i.toInt.toNat + 1)
    (hs : s'.toInt = u + k) (hm : m'.toInt = v + j) (hn : n'.toInt = w + t) : leftover sp i' org lits sq s' m' n' := by
  have a := H.fseq; have b := H.flit; have c := H.fsize
  obtain ⟨-, -, P⟩ := H.more h
  refine ⟨?_, L.2.1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [hi, show s'.toInt.toNat = u + k by omega, show m'.toInt.toNat = v + j by omega, show n'.toInt.toNat = w + t by omega]; exact P
/-! ### Which sequences are new -/
theorem list_get {α} [Inhabited α] {a : Slice α} {x : α} (h : x ∈ a.data.toList) : ∃ k : Nat, k < a.data.size ∧ a.data[k]! = x := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
  have hk' : k < a.data.size := by simpa using hk
  exact ⟨k, hk', by rw [getElem!_pos _ k hk']; simpa using e⟩
theorem rewritten_none (e : sp.offsets.data.size = 0) : rewritten sp sp sq sq 0 := by
  have n : sp.offsets.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using e)
  exact ⟨rfl, rfl, by omega, fun x h => by rw [n] at h; exact (nomatch h), fun k _ => ⟨rfl, .inl rfl⟩⟩
/-- The sequences of the next part are as they were. -/
theorem piece_nums {u k : Nat} (R : rewritten sp0 sp sq sq0 s) (z : (part.data.size : Int) = n.toInt - s.toInt) (g : ∀ k : Nat, k < part.data.size → part.data[k]! = sq0.data[s.toInt.toNat + k]!) (hs : s.toInt = u) (hn : n.toInt = u + k) (h : u + k ≤ sq.data.size) :
    nums part = ((nums sq).drop u).take k ∧ part.data.size = k ∧ ∀ j : Nat, j < k → (part.data[j]!).offset = (sq.data[u + j]!).offset := by
  obtain ⟨-, z1, -, -, all⟩ := R
  have pz : part.data.size = k := by omega
  have at' : ∀ j : Nat, j < k → (part.data[j]!).offset = (sq.data[u + j]!).offset ∧ asNum part.data[j]! = asNum sq.data[u + j]! := fun j hj => by
    have a := g j (by omega); rw [show s.toInt.toNat = u by omega] at a
    obtain ⟨b, c⟩ := all (u + j) (by omega)
    have c : (sq0.data[u + j]!).offset = (sq.data[u + j]!).offset := by rcases c with c | ⟨c, -⟩; exact c; omega
    rw [a]; refine ⟨c, ?_⟩; rw [b]; show Num.mk _ _ _ = Num.mk _ _ _; rw [c]
  refine ⟨?_, pz, fun j hj => (at' j hj).1⟩
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < k := by simpa [pz] using h1
  have a := (at' j hj).2
  rw [getElem!_pos part.data j (by omega), getElem!_pos sq.data _ (by omega)] at a
  simpa using a
theorem ofNat_small {k : Nat} (h : k < 131072) : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
/-- `resolveReps` and `encodeBlock` have changed the part, and it is copied back. -/
theorem rewritten_next {u k : Nat} {s' k' : Int64} (R : rewritten sp0 sp sq sq0 s) (P : part.data.size = k ∧ (∀ j : Nat, j < k → part.data[j]! = sq0.data[u + j]!)) (N : noted sp sp1 part part1 s k') (A : numbered part1 s2)
    (hs : s.toInt = u) (hs' : s'.toInt = u + k) (h : u + k ≤ sq.data.size) (z : s1.data.size = sq0.data.size) (g : ∀ j : Nat, s1.data[j]! = if u ≤ j ∧ j < u + k then s2.data[j - u]! else sq0.data[j]!) (hz : part1.data.size = k) (big : sq.data.size < 131072) (hk' : k ≤ k'.toInt.toNat) :
    rewritten sp0 sp1 sq s1 s' := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := R
  obtain ⟨t, n1, n2, n3, n4, n5⟩ := N
  obtain ⟨a1, a2⟩ := A
  obtain ⟨p1, p2⟩ := P
  have sn : s.toInt.toNat = u := by omega
  have sn' : s'.toInt.toNat = u + k := by omega
  have po : ∀ j : Nat, j < k → (part.data[j]!).offset = (sq.data[u + j]!).offset := fun j hj => by
    rw [p2 j hj]; rcases (r5 (u + j) (by omega)).2 with c | ⟨c, -⟩; exact c; omega
  have in_t : ∀ x ∈ t, ∃ j : Nat, j < k ∧ x.data.toList = [UInt32.ofNat (u + j), (sq.data[u + j]!).offset] := fun x hx => by
    obtain ⟨j, j1, j2⟩ := n4 x hx
    exact ⟨j, by omega, by rw [j2, sn, po j (by omega)]⟩
  have tl : sp1.offsets.data.size = sp.offsets.data.size + t.length := by have := congrArg List.length n1; simpa using this
  refine ⟨by rw [n2, r1], by omega, ?_, fun x hx => ?_, fun j hj => ?_⟩
  · omega
  · rw [n1] at hx; rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨j, j1, j2, j3⟩ := r4 x hx; exact ⟨j, by omega, j2, j3⟩
    · obtain ⟨j, j1, j2⟩ := in_t x hx; exact ⟨u + j, by omega, by omega, j2⟩
  · by_cases b : u ≤ j ∧ j < u + k
    · obtain ⟨j', rfl⟩ : ∃ j', j = u + j' := ⟨j - u, by omega⟩
      have g := g (u + j'); rw [ite_eq_left b, Nat.add_sub_cancel_left] at g
      have a := a2 j' (by omega)
      have q := (r5 (u + j') hj).1; rw [← p2 j' (by omega), po j' (by omega)] at q
      rcases n5 j' (by omega) with c | ⟨c, x, x1, x2⟩
      · rw [c, q] at a
        rw [g, a]; exact ⟨rfl, .inl rfl⟩
      · rw [c, q] at a
        rw [g, a]; exact ⟨rfl, .inr ⟨by omega, x, by rw [n1]; exact List.mem_append.2 (.inr x1), by rw [x2, sn, po j' (by omega)]⟩⟩
    · have g := g j; rw [ite_eq_right b] at g
      rw [g]; refine ⟨(r5 j hj).1, ?_⟩
      rcases (r5 j hj).2 with c | ⟨c, x, x1, x2⟩
      · exact .inl c
      · exact .inr ⟨by omega, x, by rw [n1]; exact List.mem_append.2 (.inl x1), x2⟩
/-! ### All parts, and the sequences put back -/
/-- `restore` takes what the parts have changed. -/
theorem rewritten_within (R : rewritten sp0 sp sq sq0 s) (z : sq.data.size < 131072) : within sp sq0 := fun k hk => by
  obtain ⟨j, j1, j2, j3⟩ := R.2.2.2.1 _ (Array.getElem_mem_toList hk)
  rw [← getElem!_pos sp.offsets.data k hk] at j3
  have z' : (sp.offsets.data[k]!).data.size = 2 := by have := congrArg List.length j3; simpa using this
  refine ⟨z', ?_⟩
  have e := congrArg (fun l : List UInt32 => l.getD 0 0) j3
  have e : (sp.offsets.data[k]!).data[0]! = UInt32.ofNat j := by simpa [getElem!_pos, z'] using e
  rw [e, ofNat_small (by omega), R.2.1]; exact j2
/-- All is as before, but for the codes. -/
theorem put_back (R : rewritten sp0 sp sq sq0 s) (P : putBack sp sq0 s1 i) (h : sp.offsets.data.size ≤ i.toInt.toNat) (z : sq.data.size < 131072) : numbered sq s1 := by
  obtain ⟨-, r2, -, r4, r5⟩ := R
  obtain ⟨p1, p2⟩ := P
  have pair : ∀ x ∈ sp.offsets.data.toList, ∃ j : Nat, j < sq.data.size ∧ (x.data[0]!).toNat = j ∧ x.data[1]! = (sq.data[j]!).offset := fun x hx => by
    obtain ⟨j, -, j2, j3⟩ := r4 x hx
    have z' : x.data.size = 2 := by have := congrArg List.length j3; simpa using this
    have e := congrArg (fun l : List UInt32 => l.getD 0 0) j3; have e' := congrArg (fun l : List UInt32 => l.getD 1 0) j3
    have e : x.data[0]! = UInt32.ofNat j := by simpa [getElem!_pos, z'] using e
    exact ⟨j, j2, by rw [e, ofNat_small (by omega)], by simpa [getElem!_pos, z'] using e'⟩
  refine ⟨by omega, fun k hk => ?_⟩
  obtain ⟨a, b⟩ := r5 k hk
  rcases p2 k (by omega) with ⟨j, -, j2, j3, j4⟩ | ⟨n, e⟩
  · obtain ⟨j', k1, k2, k3⟩ := pair _ (Array.getElem_mem_toList j2)
    rw [← getElem!_pos sp.offsets.data j j2] at k2 k3
    obtain rfl : j' = k := by omega
    rw [j4, k3, a]
  · rcases b with b | ⟨-, x, x1, x2⟩
    · rw [e, a, b]
    · obtain ⟨j, hj, rfl⟩ := list_get x1
      obtain ⟨j', k1, k2, k3⟩ := pair _ x1
      have e := congrArg (fun l : List UInt32 => l.getD 0 0) x2
      have z' : (sp.offsets.data[j]!).data.size = 2 := by have := congrArg List.length x2; simpa using this
      have e : (sp.offsets.data[j]!).data[0]! = UInt32.ofNat k := by simpa [getElem!_pos, z'] using e
      exact absurd (by rw [e, ofNat_small (by omega)]) (n j (by omega) hj)
end
/-! ### The blocks of the parts -/
section
variable {sp : blockSplit} {sq part part1 : Slice seq} {org lits orgp litp o r r1 : Slice UInt8} {i s m n s' m' n' : Int64} {p c q c2 d2 q' : Slice UInt32} {S E E' : huff0Scratch} {d x : Option huff0Scratch} {used used' gone popped fin b : Bool}
  {l0 f0 m0 l1 f1 m1 l2 f2 m2 : fseEncoder} {u v w j k t : Nat}
abbrev thinks (S : huff0Scratch) (d : Option huff0Scratch) (used : Bool) (l f m : fseEncoder) : Thinks := ⟨hd S, if used then none else dt d, kpo3 l f m⟩
theorem ongoing_iff : ongoing S d E used l0 f0 m0 l1 f1 m1 p c q org lits sq s m n o r ↔ ∃ out, nb r = nb o ++ out ∧ Going (thinks S d false l0 f0 m0) (thinks E d used l1 f1 m1) (pv p) (pv c) (pv q) (nums sq) (nb lits) (nb org) s.toInt.toNat m.toInt.toNat n.toInt.toNat out := Iff.rfl
theorem completed_iff : completed fin S d E used l0 f0 m0 l1 f1 m1 p org lits sq o r ↔ ∃ out, nb r = nb o ++ out ∧ Finished fin (thinks S d false l0 f0 m0) (thinks E d used l1 f1 m1) (pv p) (nums sq) (nb lits) (nb org) out := Iff.rfl
theorem ongoing_none (P : parsed p org lits sq) : ongoing S d S false l0 f0 m0 l0 f0 m0 p p p org lits sq 0 0 0 o o :=
  ongoing_iff.2 ⟨[], (List.append_nil _).symm, .none P⟩
/-- What some decoder makes of the next part. -/
theorem piece_makes (G : ongoing S d E used l0 f0 m0 l1 f1 m1 p c q org lits sq s m n o r) (H : Has sp i.toInt.toNat org lits sq u v w j k t) (hi : i.toInt.toNat < sp.parts.data.size) (hs : s.toInt = u) (hm : m.toInt = v) (hn : n.toInt = w) :
    ∃ z hist r', Makes z hist (pv c) (((nums sq).drop u).take k) (((nb lits).drop v).take j) (((nb org).drop w).take t) r' := by
  obtain ⟨-, -, ⟨z, hist, r', M⟩, -⟩ := ongoing_iff.1 G
  rw [show s.toInt.toNat = u by omega, show m.toInt.toNat = v by omega, show n.toInt.toNat = w by omega] at M
  have f1 := H.fseq; have f2 := H.flit; have f3 := H.fsize
  have tj : (((nb lits).drop v).take j).length = j := by rw [List.length_take, List.length_drop, nb_len]; omega
  rcases Nat.lt_or_ge (i.toInt.toNat + 1) sp.parts.data.size with h | h
  · obtain ⟨-, e, -⟩ := H.more h
    rw [← List.take_append_drop k ((nums sq).drop u), ← List.take_append_drop j ((nb lits).drop v)] at M
    obtain ⟨r1, -, M1, -⟩ := M.cut (by rw [tj]; exact e)
    rw [tj, ← H.makes] at M1
    exact ⟨z, hist, r1, M1⟩
  · obtain ⟨a, b, c⟩ := H.last (by omega)
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by rw [List.length_drop, nb_len]; omega), List.take_of_length_le (by rw [List.length_drop, nb_len]; omega)]
    exact ⟨z, hist, r', M⟩
theorem small_mem (A : small sq) : Small (nums sq) := fun q h => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  obtain ⟨k, hk, rfl⟩ := list_get hy
  have := A k hk; exact ⟨by show 1 ≤ (sq.data[k]!).offset.toNat; omega, by show (sq.data[k]!).offset.toNat < _; omega⟩
theorem piece_followed (P : nums part = ((nums sq).drop u).take k) (A : small sq) {z : Nat} {hist : List Nat} {r' : Prev} {a b : List Nat} (M : Makes z hist (pv c) (((nums sq).drop u).take k) a b r') : followed part c := by
  obtain ⟨s, left, _, _, x, -, -⟩ := M
  refine ⟨⟨a.length, (s, r', left), ?_⟩, ?_⟩
  · show resolve (nums part) (pv c) _ = _; rw [P]; exact x
  · show Small (nums part); rw [P]; exact fun q h => small_mem A q (List.mem_of_mem_drop (List.mem_of_mem_take h))
theorem settled_whole (A : settled part part1 1099511627776 c q c2 d2) (z : part.data.size < 1048576) : part1.data.size = part.data.size ∧ nums part1 = resolved (pv c) (pv q) (nums part) ∧ pv c2 = moves (pv c) (nums part) ∧ pv d2 = moves (pv q) (nums part1) ∧ Small (nums part1) := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := A
  have e : (Int64.toInt 1099511627776).toNat = 1099511627776 := rfl
  rw [e] at a2 a3 a4 a5
  have t1 : part.data.toList.take 1099511627776 = part.data.toList := List.take_of_length_le (by simp; omega)
  have t2 : part1.data.toList.take 1099511627776 = part1.data.toList := List.take_of_length_le (by simp; omega)
  rw [t1, t2] at a2; rw [t1] at a3; rw [t2] at a4 a5
  exact ⟨a1, a2, a3, a4, a5⟩
theorem piece_made (P : nums part = ((nums sq).drop u).take k) (A : settled part part1 1099511627776 c q c2 d2) (z : part.data.size < 1048576) (ho : nb orgp = ((nb org).drop w).take t) (hl : nb litp = ((nb lits).drop v).take j)
    (M : ∃ z hist r', Makes z hist (pv c) (((nums sq).drop u).take k) (((nb lits).drop v).take j) (((nb org).drop w).take t) r') : made orgp litp part1 := by
  obtain ⟨z', hist, r', M⟩ := M
  obtain ⟨a1, a2, -, -, a5⟩ := settled_whole A z
  obtain ⟨r2, M⟩ := M.resolved (d := pv q)
  refine ⟨⟨z', hist, pv q, r2, ?_⟩, fun k hk => ?_⟩
  · show Makes z' hist (pv q) (nums part1) (nb litp) (nb orgp) r2; rw [a2, P, ho, hl]; exact M
  · have := a5 (asNum part1.data[k]!) (List.mem_map_of_mem (by rw [getElem!_pos part1.data k hk]; exact Array.getElem_mem_toList hk)); exact this
theorem two_is {y : UInt8} : (y >>> 1) &&& 3 = 2 ↔ y.toNat / 2 % 4 = 2 := by
  rw [← UInt8.toNat_inj, UInt8.toNat_and, UInt8.toNat_shiftRight]
  show (y.toNat >>> 1) &&& (2 ^ 2 - 1) = 2 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
/-- The type of the block that is behind `r`. -/
theorem typed_at {blk : List Nat} (h : nb r1 = nb r ++ blk) (z : 3 ≤ blk.length) : r.data.size + 3 ≤ r1.data.size ∧ ((r1.data[r.data.size]! >>> 1) &&& 3 = 2 ↔ typed blk = 2) := by
  have n := congrArg List.length h
  rw [List.length_append, nb_len, nb_len] at n
  refine ⟨by omega, ?_⟩
  have e := congrArg (fun l : List Nat => l.getD r.data.size 0) h
  simp only [List.getD_eq_getElem?_getD] at e
  rw [List.getElem?_append_right (by rw [nb_len]; exact Nat.le_refl _), nb_len, Nat.sub_self] at e
  have hk : r.data.size < r1.data.size := by omega
  rw [two_is]; unfold typed; rw [List.getD_eq_getElem?_getD, ← e, getElem!_pos r1.data _ hk]; simp [hk]
theorem blocked_out (B : blocked b E x E' gone popped l1 f1 m1 l2 f2 m2 orgp litp part1 r r1) : ∃ blk, nb r1 = nb r ++ blk ∧ Encoded b ⟨hd E, dt x, kpo3 l1 f1 m1⟩ (thinks E' x gone l2 f2 m2) popped blk (nums part1) (nb litp) (nb orgp) := B
theorem hdr_in (B : blocked b E x E' gone popped l1 f1 m1 l2 f2 m2 orgp litp part1 r r1) : r.data.size + 3 ≤ r1.data.size := by
  obtain ⟨blk, h, g⟩ := blocked_out B; exact (typed_at h g.long).1
/-- The block of the next part. -/
theorem step_on (G : ongoing S d E used l0 f0 m0 l1 f1 m1 p c q org lits sq s m n o r) (B : blocked b E x E' gone popped l1 f1 m1 l2 f2 m2 orgp litp part1 r r1) (H : Has sp i.toInt.toNat org lits sq u v w j k t) (hi : i.toInt.toNat < sp.parts.data.size)
    (hs : s.toInt = u) (hm : m.toInt = v) (hn : n.toInt = w) (P : nums part = ((nums sq).drop u).take k) (A : settled part part1 1099511627776 c q c2 d2) (z : part.data.size < 1048576) (ho : nb orgp = ((nb org).drop w).take t) (hl : nb litp = ((nb lits).drop v).take j)
    (hx : dt x = if used then none else dt d) (hg : used' = (gone || used)) (len : r1.data.size ≤ r.data.size + orgp.data.size + 3)
    (hq : q' = if (r1.data[r.data.size]! >>> 1) &&& 3 = 2 then (if popped then q else d2) else q) (hb : b = (fin && decide (i.toInt.toNat + 1 = sp.parts.data.size))) :
    (∀ s' m' n' : Int64, i.toInt.toNat + 1 < sp.parts.data.size → s'.toInt = u + k → m'.toInt = v + j → n'.toInt = w + t → ongoing S d E' used' l0 f0 m0 l2 f2 m2 p c2 q' org lits sq s' m' n' o r1) ∧
      (i.toInt.toNat + 1 = sp.parts.data.size → completed fin S d E' used' l0 f0 m0 l2 f2 m2 p org lits sq o r1) := by
  obtain ⟨out, e, G⟩ := ongoing_iff.1 G
  rw [show s.toInt.toNat = u by omega, show m.toInt.toNat = v by omega, show n.toInt.toNat = w by omega] at G
  obtain ⟨blk, h, g⟩ := blocked_out B
  have ty := (typed_at h g.long).2
  obtain ⟨a1, a2, a3, a4, a5⟩ := settled_whole A z
  have e' : nb r1 = nb o ++ (out ++ blk) := by rw [h, e, List.append_assoc]
  have bl : blk.length ≤ (((nb org).drop w).take t).length + 3 := by
    have := congrArg List.length h; rw [List.length_append, nb_len, nb_len] at this; rw [← ho, nb_len]; omega
  have th : thinks E' x gone l2 f2 m2 = thinks E' d used' l2 f2 m2 := by unfold thinks; rw [hx, hg]; cases gone <;> rfl
  rw [th, hx, a2, P, hl, ho] at g
  have f1 := H.fseq; have f2' := H.flit; have f3 := H.fsize
  constructor
  · intro s' m' n' h1 hs' hm' hn'
    obtain ⟨-, u1, -⟩ := H.more h1
    have hb : b = false := by rw [hb, decide_eq_false (by omega), Bool.and_false]
    subst hb
    have N := G.next u1 (by rw [List.length_drop, nb_len]; omega) H.makes g bl
    refine ongoing_iff.2 ⟨_, e', ?_⟩
    rw [show s'.toInt.toNat = u + k by omega, show m'.toInt.toNat = v + j by omega, show n'.toInt.toNat = w + t by omega, a3, P]
    have qe : pv q' = if popped = false ∧ typed blk = 2 then moves (pv q) (resolved (pv c) (pv q) (((nums sq).drop u).take k)) else pv q := by
      rw [hq, ← P, ← a2, ← a4]
      by_cases y : typed blk = 2
      · rw [ite_eq_left (ty.2 y)]; cases popped <;> simp [y]
      · rw [ite_eq_right (fun y' => y (ty.1 y')), ite_eq_right fun y' => y y'.2]
    rw [qe]; exact N
  · intro h1
    obtain ⟨b1, b2, b3⟩ := H.last h1
    have hb : b = fin := by rw [hb, decide_eq_true h1, Bool.and_true]
    subst hb
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by rw [List.length_drop, nb_len]; omega), List.take_of_length_le (by rw [List.length_drop, nb_len]; omega)] at g
    rw [List.take_of_length_le (by rw [List.length_drop, nb_len]; omega)] at bl
    exact completed_iff.2 ⟨_, e', G.last g bl⟩
theorem parsed_size (P : parsed p org lits sq) : (lits.data.size : Int) ≤ org.data.size := by
  obtain ⟨_, _, _, M⟩ := P
  have := M.sizes.1; simp only [List.length_map, Array.length_toList] at this; omega
/-- What a turn of the loop begins with. -/
theorem turn_facts {sp0 : blockSplit} {sq0 : Slice seq} {l o' : Int64} {oo res : Slice UInt8} (R : rewritten sp0 sp sq sq0 s)
    (I : i.toInt < (sp.parts.data.size : Int) → (i.toInt ≤ s.toInt ∧ leftover sp i org lits sq s l o') ∧ ongoing S d E used l0 f0 m0 l1 f1 m1 p c q org lits sq s l o' oo res)
    (h0 : 0 ≤ i.toInt) (hi : i.toInt < (sp0.parts.data.size : Int)) (zo : (org.data.size : Int) ≤ 131072) (zl : (sq.data.size : Int) < 131072) (zp : (lits.data.size : Int) ≤ org.data.size) :
    ∃ u v w j k t : Nat, Has sp i.toInt.toNat org lits sq u v w j k t ∧ s.toInt = u ∧ l.toInt = v ∧ o'.toInt = w ∧ (s + (sp.parts.data[i.toInt.toNat]!).seqs).toInt = u + k ∧ (l + (sp.parts.data[i.toInt.toNat]!).lits).toInt = v + j ∧
      (o' + (sp.parts.data[i.toInt.toNat]!).size).toInt = w + t ∧ (sp.parts.data[i.toInt.toNat]!).size.toInt = t ∧ (i + 1).toInt = i.toInt + 1 ∧ sp.parts = sp0.parts ∧ i.toInt.toNat < sp.parts.data.size ∧ i.toInt ≤ u ∧
      u + k ≤ sq.data.size ∧ v + j ≤ lits.data.size ∧ w + t ≤ org.data.size ∧ sq0.data.size = sq.data.size ∧ (i.toInt.toNat + 1 < sp.parts.data.size → 1 ≤ k) ∧ (sp.offsets.data.size : Int) ≤ u ∧
      leftover sp i org lits sq s l o' ∧ ongoing S d E used l0 f0 m0 l1 f1 m1 p c q org lits sq s l o' oo res := by
  have e : sp.parts = sp0.parts := by rw [R.1]
  obtain ⟨⟨a, L⟩, G⟩ := I (by rw [e]; exact hi)
  obtain ⟨u, v, w, j, k, t, hu, hv, hw, h1, h2, h3, H⟩ := has_of L h0 (by rw [e]; exact hi)
  have f1 := H.fseq; have f2 := H.flit; have f3 := H.fsize; have f4 := H.makes
  have q1 := R.2.1; have q2 := R.2.2.1
  exact ⟨u, v, w, j, k, t, H, hu, hv, hw, by rw [add_ok ⟨by omega, by omega, by omega, by omega⟩]; omega, by rw [add_ok ⟨by omega, by omega, by omega, by omega⟩]; omega, by rw [add_ok ⟨by omega, by omega, by omega, by omega⟩]; omega, h3,
    inc_ok h0 (by omega), e, by rw [e]; omega, by omega, f1, f2, f3, q1, fun h => (H.more h).1, by omega, L, G⟩
theorem or_used (h : gone = true ∧ used' = true ∨ ¬ gone = true ∧ used' = used) : used' = (gone || used) := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [h]; rfl
  · simp at h; rw [h]; rfl
theorem or_ite {α} {C : Prop} [Decidable C] {x a b : α} (h : C ∧ x = a ∨ ¬ C ∧ x = b) : x = if C then a else b := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
theorem or_reps {C : Prop} [Decidable C] {x : Slice UInt32} (h : C ∧ q' = x ∨ ¬ C ∧ q' = q) (g : popped = true ∧ x = q ∨ ¬ popped = true ∧ x = d2) : q' = if C then (if popped then q else d2) else q := by rw [or_ite h, or_ite g]
theorem near_reps {C : Prop} [Decidable C] (h : q' = if C then (if popped then q else d2) else q) (a : near q) (b : near d2) (a' : (q.data.size : Int) = 3) (b' : (d2.data.size : Int) = 3) : near q' ∧ (q'.data.size : Int) = 3 := by
  rw [h]; split <;> (try split) <;> first | exact ⟨a, a'⟩ | exact ⟨b, b'⟩
theorem last_of {b1 b0 y : Bool} (g : (b0 = true ∧ ∃ a, sp = a ∧ y = decide (i = a.parts.len - 1)) ∨ ¬ b0 = true ∧ y = false) (h : b1 = true ↔ y = true) (h0 : 0 ≤ i.toInt) (hi : i.toInt.toNat < sp.parts.data.size) :
    b1 = (b0 && decide (i.toInt.toNat + 1 = sp.parts.data.size)) := by
  have e : b1 = y := Bool.eq_iff_iff.2 h
  subst e
  rcases g with ⟨rfl, _, rfl, g⟩ | ⟨g, rfl⟩
  · rw [g, Bool.true_and]
    have l := len_int sp.parts; have o : Int64.toInt 1 = 1 := rfl
    have m : (sp.parts.len - 1).toInt = sp.parts.data.size - 1 := by rw [sub_less (by rw [o]; omega) (by rw [o]; omega), l, o]
    refine decide_eq_decide.2 ⟨fun h => by rw [h] at h0 hi ⊢; omega, fun h => Int64.toInt_inj.1 (by omega)⟩
  · simp at g; rw [g]; rfl
/-- The dictionary's table for the next part. -/
theorem unused_dt (h : d = none ∨ used = true → x = none) (g : ¬ d = none ∧ ¬ used = true → ¬ x = none ∧ huffEqual (d.getD default) (x.getD default)) : (dt x = if used then none else dt d) ∧ ((¬ d = none → huffReady (d.getD default)) → ¬ x = none → huffReady (x.getD default)) := by
  cases d with
  | none => obtain rfl := h (.inl rfl); exact ⟨by cases used <;> rfl, fun _ n => absurd rfl n⟩
  | some d =>
    cases used with
    | true => obtain rfl := h (.inr rfl); exact ⟨rfl, fun _ n => absurd rfl n⟩
    | false =>
      obtain ⟨n, e⟩ := g ⟨nofun, nofun⟩
      cases x with
      | none => exact absurd rfl n
      | some x => obtain rfl : x = d := e; exact ⟨rfl, fun h _ => h nofun⟩
theorem waits_before (W : waits E d used) (h : dt x = if used then none else dt d) : waits E x false := by
  show (hd E).Waits (dt x); rw [h]; exact W
theorem waits_after (W : waits E x gone) (h : dt x = if used then none else dt d) (g : used' = (gone || used)) : waits E d used' := by
  have W : (hd E).Waits (if gone then none else dt x) := W
  show (hd E).Waits (if used' then none else dt d); rw [g]; rw [h] at W; cases gone <;> exact W
/-- The part goes back. -/
theorem spliced {tail pasted s0 s1 s2 : Slice seq} {e : Int64} {u k : Nat} (hs : s.toInt = u) (he : e.toInt = (s0.data.size : Int)) (h : u + k ≤ s0.data.size) (z2 : s2.data.size = k) (zt : (tail.data.size : Int) = e.toInt - s.toInt) (gt : ∀ k : Nat, k < tail.data.size → tail.data[k]! = s0.data[s.toInt.toNat + k]!)
    (gp : ∀ k : Nat, k < tail.data.size → pasted.data[k]! = if k < s2.data.size then s2.data[k]! else tail.data[k]!) (g : ∀ k : Nat, s1.data[k]! = if s.toInt.toNat ≤ k ∧ k < e.toInt.toNat then pasted.data[k - s.toInt.toNat]! else s0.data[k]!) :
    ∀ j : Nat, s1.data[j]! = if u ≤ j ∧ j < u + k then s2.data[j - u]! else s0.data[j]! := fun j => by
  have sn : s.toInt.toNat = u := by omega
  rw [g j, sn]
  by_cases a : u ≤ j ∧ j < e.toInt.toNat
  · rw [ite_eq_left a, gp _ (by omega)]
    by_cases b : j < u + k
    · rw [ite_eq_left (by omega), ite_eq_left ⟨a.1, b⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), gt _ (by omega), sn]; congr 1; omega
  · rw [ite_eq_right a, ite_eq_right (by omega)]
theorem rewritten_all {sp0 : blockSplit} {sq0 : Slice seq} (R : rewritten sp0 sp sq sq0 s) (h : s.toInt < 131072) : rewritten sp0 sp sq sq0 1099511627776 := by
  have e : (Int64.toInt 1099511627776).toNat = 1099511627776 := rfl
  obtain ⟨r1, r2, r3, r4, r5⟩ := R
  refine ⟨r1, r2, by rw [e]; omega, fun x h => ?_, fun k h => ?_⟩ <;> rw [e]
  · obtain ⟨k, a, b⟩ := r4 x h; exact ⟨k, by omega, b⟩
  · obtain ⟨a, b⟩ := r5 k h; exact ⟨a, b.imp_right fun b => ⟨by omega, b.2⟩⟩
theorem rewritten_parts {sp0 : blockSplit} {sq0 : Slice seq} (R : rewritten sp0 sp sq sq0 s) : sp.parts.data.size = sp0.parts.data.size := by rw [R.1]
theorem noted_parts {sp1 : blockSplit} {sq0 : Slice seq} (N : noted sp sp1 sq sq0 s n) : sp1.parts = sp.parts := by obtain ⟨_, _, h, _⟩ := N; rw [h]
theorem noted_size {sp1 : blockSplit} {sq0 : Slice seq} (N : noted sp sp1 sq sq0 s n) : sp1.parts.data.size = sp.parts.data.size := by rw [noted_parts N]
theorem leftover_parts {sp1 : blockSplit} (L : leftover sp i org lits sq s m n) (e : sp1.parts = sp.parts) : leftover sp1 i org lits sq s m n := by unfold leftover at *; rw [e]; exact L
theorem leftover_some (L : leftover sp i org lits sq s m n) : i.toInt.toNat < sp.parts.data.size := by
  rcases Nat.lt_or_ge i.toInt.toNat sp.parts.data.size with h | h
  · exact h
  · have P : Parted ((sp.parts.data.toList.drop i.toInt.toNat).map sizes) _ _ _ := L.1
    rw [List.drop_eq_nil_of_le (by simpa using h)] at P; exact P.elim
theorem followed_some (P : nums part = ((nums sq).drop u).take k) (A : small sq) (M : ∃ z hist r', Makes z hist (pv c) (((nums sq).drop u).take k) (((nb lits).drop v).take j) (((nb org).drop w).take t) r') : followed part c := by
  obtain ⟨_, _, _, M⟩ := M; exact piece_followed P A M
/-- The sequences of all parts so far. -/
theorem rewritten_turn {sp0 sp1 : blockSplit} {sq0 s1 s2 tail pasted : Slice seq} {e : Int64} (R : rewritten sp0 sp sq sq0 s) (N : noted sp sp1 part part1 s 1099511627776) (A : settled part part1 1099511627776 c q c2 d2) (B : numbered part1 s2) (hs : s.toInt = u) (hs' : s'.toInt = u + k)
    (h : u + k ≤ sq.data.size) (big : (sq.data.size : Int) < 131072) (pz : part.data.size = k) (pg : ∀ j : Nat, j < part.data.size → part.data[j]! = sq0.data[s.toInt.toNat + j]!) (z : s1.data.size = sq0.data.size) (he : e.toInt = (sq0.data.size : Int)) (zt : (tail.data.size : Int) = e.toInt - s.toInt)
    (gt : ∀ k : Nat, k < tail.data.size → tail.data[k]! = sq0.data[s.toInt.toNat + k]!) (gp : ∀ k : Nat, k < tail.data.size → pasted.data[k]! = if k < s2.data.size then s2.data[k]! else tail.data[k]!)
    (g : ∀ k : Nat, s1.data[k]! = if s.toInt.toNat ≤ k ∧ k < e.toInt.toNat then pasted.data[k - s.toInt.toNat]! else sq0.data[k]!) : rewritten sp0 sp1 sq s1 s' := by
  have z1 : part1.data.size = part.data.size := A.1
  have z2 : s2.data.size = part1.data.size := B.1
  have zq : sq0.data.size = sq.data.size := R.2.1
  refine rewritten_next R ⟨pz, fun j hj => ?_⟩ N B hs hs' h z (spliced hs he (by omega) (by omega) zt gt gp g) (by omega) (by omega) (by rw [show (Int64.toInt 1099511627776).toNat = 1099511627776 from rfl]; omega)
  have := pg j (by omega); rwa [show s.toInt.toNat = u by omega] at this
end
/-! ### `encode` -/
section
variable {sp sp0 : blockSplit} {sq sq1 sq2 sq3 : Slice seq} {org lits o r r1 : Slice UInt8} {i size n : Int64} {reps : Slice UInt32} {S S1 E : huff0Scratch} {d : Option huff0Scratch} {used popped fin split : Bool} {k : splitSaved} {l0 f0 m0 l1 f1 m1 l2 f2 m2 : fseEncoder}
theorem splits_iff : splits fin split S d E used l0 f0 m0 l1 f1 m1 reps org lits sq o r ↔ ∃ out, nb r = nb o ++ out ∧ ∀ window start p, (split = true → p = pv reps) → Splits window start fin (thinks S d false l0 f0 m0) (thinks E d used l1 f1 m1) p (nums sq) (nb lits) (nb org) out := Iff.rfl
theorem out_len {out : List Nat} (h : nb r = nb o ++ out) (z : (r.data.size : Int) ≤ o.data.size + org.data.size + 3) : out.length ≤ (nb org).length + 3 := by
  have := congrArg List.length h; rw [List.length_append, nb_len, nb_len] at this; rw [nb_len]; omega
theorem splits_blocked (B : blocked fin S d E used popped l0 f0 m0 l1 f1 m1 org lits sq1 o r) (N : numbered sq sq1) (W : waits E d used) (z : (r.data.size : Int) ≤ o.data.size + org.data.size + 3) : splits fin split S d E used l0 f0 m0 l1 f1 m1 reps org lits sq o r := by
  obtain ⟨blk, h, g⟩ := blocked_out B
  rw [nums_same N] at g
  exact splits_iff.2 ⟨blk, h, fun window start p _ => (g.finished (out_len h z)).splits (out_len h z) W⟩
theorem splits_completed (C : completed fin S d E used l0 f0 m0 l1 f1 m1 reps org lits sq1 o r) (N : numbered sq sq1) (h : split = true) (W : waits E d used) (z : (r.data.size : Int) ≤ o.data.size + org.data.size + 3) : splits fin split S d E used l0 f0 m0 l1 f1 m1 reps org lits sq o r := by
  obtain ⟨out, e, F⟩ := completed_iff.1 C
  rw [nums_same N] at F
  exact splits_iff.2 ⟨out, e, fun window start p hp => by rw [hp h]; exact F.splits (out_len e z) W⟩
/-- What `restore` gives back is what the encoder had. -/
theorem saved_same (A : saved k S l0 f0 m0) (B : saved k S1 l1 f1 m1) : (hd S1).prev = (hd S).prev ∧ S1.Reuse = S.Reuse ∧ l1 = l0 ∧ f1 = f0 ∧ m1 = m0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := A; obtain ⟨b1, b2, b3, b4, b5⟩ := B
  exact ⟨b1.symm.trans a1, b2.symm.trans a2, b3.symm.trans a3, b4.symm.trans a4, b5.symm.trans a5⟩
theorem saved_previous (A : saved k S l0 f0 m0) (B : saved k S1 l1 f1 m1) : (previous 0 l0 → previous 0 l1) ∧ (previous 1 f0 → previous 1 f1) ∧ (previous 2 m0 → previous 2 m1) := by
  obtain ⟨-, -, rfl, rfl, rfl⟩ := saved_same A B; exact ⟨id, id, id⟩
theorem saved_standing (A : saved k S l0 f0 m0) (B : saved k S1 l1 f1 m1) : (hd S1).standing (dt d) = (hd S).standing (dt d) ∧ (hd S1).reuse = (hd S).reuse := by
  obtain ⟨a, b, -⟩ := saved_same A B
  have c : (hd S1).reuse = (hd S).reuse := congrArg (fun x : UInt8 => policy x.toNat) b
  exact ⟨by cases d; · simp only [Held.standing, Option.map_none, a, c]
            · rfl, c⟩
theorem waits_saved (A : saved k S l0 f0 m0) (B : saved k S1 l1 f1 m1) (W : waits S d false) : waits S1 d false := fun n => (saved_standing (d := d) A B).2.trans (W n)
theorem splits_restored (C : blocked fin S1 d E used popped l1 f1 m1 l2 f2 m2 org lits sq1 o r) (A : saved k S l0 f0 m0) (B : saved k S1 l1 f1 m1) (N : numbered sq sq1) (W : waits E d used) (z : (r.data.size : Int) ≤ o.data.size + org.data.size + 3) :
    splits fin split S d E used l0 f0 m0 l2 f2 m2 reps org lits sq o r := by
  obtain ⟨-, -, rfl, rfl, rfl⟩ := saved_same A B
  have c := (saved_standing (d := d) A B).1
  obtain ⟨blk, h, g⟩ := blocked_out C
  rw [nums_same N] at g
  refine splits_iff.2 ⟨blk, h, fun window start p _ => ?_⟩
  have F : Finished fin (thinks S d false l1 f1 m1) (thinks E d used l2 f2 m2) p (nums sq) (nb lits) (nb org) blk := (g.finished (out_len h z)).before fun x R => ⟨by show ((hd S1).standing (dt d)).Agrees x.tree; rw [c]; exact R.1, R.2⟩
  exact F.splits (out_len h z) W
/-- The sequences of a block can be cut. -/
theorem measured_of (M : made org lits sq) (e : size.toInt = (org.data.size : Int)) (z : (org.data.size : Int) ≤ 131072) : measured sq lits size := by
  obtain ⟨⟨_, _, _, _, M⟩, -⟩ := M
  obtain ⟨a, b⟩ := M.sizes
  simp only [List.length_map, Array.length_toList, List.map_map] at a b
  exact ⟨by rw [e, a, Int.natCast_add]; rfl, b, by omega⟩
theorem made_numbered (M : made org lits sq) (N : numbered sq sq1) : made org lits sq1 := by
  obtain ⟨⟨w, h, p, r, M⟩, g⟩ := M
  have M : Makes w h p (nums sq) (nb lits) (nb org) r := M
  refine ⟨⟨w, h, p, r, by show Makes w h p (nums sq1) (nb lits) (nb org) r; rw [nums_same N]; exact M⟩, fun k hk => ?_⟩
  rw [N.1] at hk; rw [N.2 k hk]; exact g k hk
theorem parsed_numbered (M : parsed reps org lits sq) (N : numbered sq sq1) : parsed reps org lits sq1 := by
  obtain ⟨w, h, r, M⟩ := M
  have M : Makes w h (pv reps) (nums sq) (nb lits) (nb org) r := M
  exact ⟨w, h, r, by show Makes w h (pv reps) (nums sq1) (nb lits) (nb org) r; rw [nums_same N]; exact M⟩
theorem leftover_all (P : parted sq lits size sp) (E : emptied sp sp0) (e : size.toInt = (org.data.size : Int)) : leftover sp0 0 org lits sq 0 0 0 := by
  have z : Int64.toInt 0 = 0 := rfl
  have q : sp0.parts = sp.parts := by rw [E.1]
  obtain ⟨p1, p2⟩ := P
  unfold leftover; rw [q, z]
  refine ⟨?_, p2, by omega, by omega, by omega, by omega, by omega, by omega⟩
  simp only [Int.toNat_zero, List.drop_zero, Nat.sub_zero]
  rw [e, Int.toNat_natCast] at p1; exact p1
theorem emptied_size (E : emptied sp sp0) : (sp0.offsets.data.size : Int) = 0 := by have := E.2; omega
theorem rewritten_size (R : rewritten sp0 sp sq sq1 n) : sp.offsets.data.size ≤ sq.data.size ∧ sq1.data.size = sq.data.size := ⟨R.2.2.1.2, R.2.1⟩
theorem put_all (R : rewritten sp0 sp sq1 sq2 n) (P : putBack sp sq2 sq3 1099511627776) (N : numbered sq sq1) (z : (sq1.data.size : Int) < 131072) : numbered sq sq3 :=
  numbered_trans N (put_back R P (by have := R.2.2.1.2; rw [show (Int64.toInt 1099511627776).toNat = 1099511627776 from rfl]; omega) (by omega))
theorem completed_cut {a : Slice UInt8} (C : completed fin S d E used l0 f0 m0 l1 f1 m1 reps org lits sq1 o r) (z : (a.data.size : Int) = Int64.toInt o.len - Int64.toInt 0) (g : ∀ k : Nat, k < a.data.size → a.data[k]! = r.data[(Int64.toInt 0).toNat + k]!) : a = o := by
  obtain ⟨out, e, -⟩ := completed_iff.1 C; exact cut_back e z g
theorem completed_len (C : completed fin S d E used l0 f0 m0 l1 f1 m1 reps org lits sq1 o r) : (o.data.size : Int) ≤ r.data.size := by
  obtain ⟨out, e, -⟩ := completed_iff.1 C; have := congrArg List.length e; rw [List.length_append, nb_len, nb_len] at this; omega
end
end encgo
