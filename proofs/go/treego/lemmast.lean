import treego.sort
import treego.height
import Bridge.CodeLoops
/-! What `buildCTableLog` needs to make the tree: the steps of `Bridge/CodeLoops.lean` in Go's numbers. -/
open Go2Lean Bridge Zstd.Written
namespace treego
variable {d e v v0 v1 : Scratch} {k q p : UInt16} {m l n r f x y l' n' : Int16} {a a1 a2 a3 : Slice UInt64} {b w w1 w2 w3 : UInt64} {c c1 c2 c3 c4 : UInt32} {z z' : UInt8} {ct : Slice cTableEntry}
/-! ### Numbers -/
theorem conv16_16i {x : UInt16} (h : x.toNat < 32768) : (conv x : Int16).toInt = x.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int16.toInt_ofInt_of_le] <;> simp <;> omega
theorem one16 : (1 : Int16).toInt = 1 := rfl
theorem two16 : (2 : Int16).toInt = 2 := rfl
theorem next16 (h0 : -1 ≤ x.toInt) (h : x.toInt < 1000) : (x + 1).toInt = x.toInt + 1 := by rw [add16] <;> rw [one16] <;> omega
theorem back16 (h0 : -1 ≤ x.toInt) (h : x.toInt < 1000) : (x - 1).toInt = x.toInt - 1 := by rw [sub16] <;> rw [one16] <;> omega
theorem at16 (x : Int16) : (conv x : Int64).toInt.toNat = x.toInt.toNat := by rw [conv16i_i]
theorem at16u (x : UInt16) : (conv x : Int64).toInt.toNat = x.toNat := by rw [conv16_i]; rfl
theorem low16u (x : UInt16) : 0 ≤ (conv x : Int64).toInt := by rw [conv16_i]; exact Int.natCast_nonneg _
theorem low16 (h : 0 ≤ x.toInt) : 0 ≤ (conv x : Int64).toInt := by rw [conv16i_i]; exact h
/-! ### What a write does to all nodes -/
theorem counted {j : Nat} (g : putCount (a.data[j]!) w c) (h : ∀ q : Nat, a1.data[q]! = if q = j then w else a.data[q]!) :
    (∀ q, sy a1 q = sy a q) ∧ (∀ q, pa a1 q = pa a q) ∧ ∀ q, cs a1 q = if q = j then c.toNat else cs a q := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · show nSym _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, t]; exact g.2.2.1
    · rw [ite_eq_right t]
  · show nParent _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, t]; exact g.2.1
    · rw [ite_eq_right t]
  · show nCount _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, ite_eq_left t]; exact g.1
    · rw [ite_eq_right t, ite_eq_right t]
theorem parented {j : Nat} (g : putParent (a.data[j]!) w m) (h : ∀ q : Nat, a1.data[q]! = if q = j then w else a.data[q]!) :
    (∀ q, sy a1 q = sy a q) ∧ (∀ q, cs a1 q = cs a q) ∧ ∀ q, pa a1 q = if q = j then m.toInt.toNat else pa a q := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · show nSym _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, t]; exact g.2.2.1
    · rw [ite_eq_right t]
  · show nCount _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, t]; exact g.1
    · rw [ite_eq_right t]
  · show nParent _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, ite_eq_left t]; have := g.2.1; omega
    · rw [ite_eq_right t, ite_eq_right t]
theorem lengthened {j : Nat} (g : putBits (a.data[j]!) w z) (h : ∀ q : Nat, a1.data[q]! = if q = j then w else a.data[q]!) :
    (∀ q, sy a1 q = sy a q) ∧ (∀ q, pa a1 q = pa a q) ∧ ∀ q, bs a1 q = if q = j then z.toNat else bs a q := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · show nSym _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, t]; exact g.2.2.1
    · rw [ite_eq_right t]
  · show nParent _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, t]; exact g.2.1
    · rw [ite_eq_right t]
  · show nBits _ = _; rw [h]; by_cases t : q = j
    · rw [ite_eq_left t, ite_eq_left t]; exact g.2.2.2
    · rw [ite_eq_right t, ite_eq_right t]
/-- A new node, and its two children. -/
theorem joined {i j j' : Nat} (g1 : putCount (a.data[i]!) w1 c) (h1 : ∀ q : Nat, a1.data[q]! = if q = i then w1 else a.data[q]!)
    (g2 : putParent (a1.data[j]!) w2 m) (h2 : ∀ q : Nat, a2.data[q]! = if q = j then w2 else a1.data[q]!) (g3 : putParent (a2.data[j']!) w3 m) (h3 : ∀ q : Nat, a3.data[q]! = if q = j' then w3 else a2.data[q]!) :
    (∀ q, sy a3 q = sy a q) ∧ (∀ q, pa a3 q = if q = j ∨ q = j' then m.toInt.toNat else pa a q) ∧ ∀ q, cs a3 q = if q = i then c.toNat else cs a q := by
  obtain ⟨s1, p1, c1⟩ := counted g1 h1; obtain ⟨s2, c2, p2⟩ := parented g2 h2; obtain ⟨s3, c3, p3⟩ := parented g3 h3
  refine ⟨fun q => by rw [s3, s2, s1], fun q => ?_, fun q => by rw [c3, c2, c1]⟩
  rw [p3, p2, p1]
  by_cases t : q = j'
  · rw [ite_eq_left t, ite_eq_left (.inr t)]
  · rw [ite_eq_right t]
    by_cases t' : q = j
    · rw [ite_eq_left t', ite_eq_left (.inl t')]
    · rw [ite_eq_right t', ite_eq_right (by omega)]
/-! ### The used symbols -/
theorem emptied.kept (K : emptied d v) : v.count = d.count ∧ v.symbolLen = d.symbolLen ∧ v.actualTableLog = d.actualTableLog := ⟨K.1, K.2.1, K.2.2.1⟩
theorem asked.by (A : asked d) (K : emptied d v) : asked v := by unfold asked; rw [K.1, K.2.1, K.2.2.1]; exact A
theorem emptied.nodes (K : emptied d v) : emptied d { v with nodes := a } := K
theorem emptied_of (A : asked d) (K : kept d v) (s : (ct.data.size : Int) = (conv v.symbolLen : Int64).toInt) (h : ∀ j : Nat, ct.data[j]! = default) : emptied d { v with cTable := ct } :=
  ⟨K.1, K.2.1, K.2.2.1, by rw [conv16_i, K.2.1] at s; exact Int.ofNat_inj.1 s, h⟩
theorem ending_start (A : asked d) (K : kept d v) (S : sorted v) : ending { v with cTable := ct } (v.symbolLen - 1) := by
  have A := A.to K; have N := A.nums
  refine ⟨S.1, ?_⟩
  rw [pred16 (by omega)]; exact Ending.start S.2 (show 1 ≤ v.symbolLen.toNat by omega)
theorem ending.lt (E : ending v k) (A : asked d) (K : emptied d v) : k.toNat < v.symbolLen.toNat ∧ v.symbolLen.toNat ≤ 256 := ⟨E.2.2.1, (A.by K).nums.2.2⟩
theorem ending_at (E : ending v k) (A : asked d) (K : emptied d v) : (conv k : Int64).toInt < v.nodes.data.size := by rw [conv16_i, E.1]; have := E.lt A K; omega
theorem ending_at' (E : ending { v with cTable := ct } k) (A : asked d) (K : emptied d { v with cTable := ct }) : (conv k : Int64).toInt < v.nodes.data.size := ending_at (v := { v with cTable := ct }) E A K
theorem get32 (x : UInt64) : (conv x : UInt32) = 0 ↔ nCount x = 0 := by rw [← UInt32.toNat_inj, Zstd.Written.get_count]; rfl
theorem ending_next (E : ending v k) (A : asked d) (K : emptied d v) (t : (conv (v.nodes.data[(conv k : Int64).toInt.toNat]!) : UInt32) = 0) : 1 ≤ k.toNat ∧ ending v (k - 1) := by
  rw [get32, at16u] at t
  obtain ⟨g, E'⟩ := E.2.next (A.by K).2 t
  exact ⟨g, E.1, by rw [pred16 g]; exact E'⟩
theorem ending_less (h : 1 ≤ k.toNat) : ((k - 1).toNat : Int).toNat < (k.toNat : Int).toNat := by rw [pred16 h]; omega
/-- The nodes `0` to `k` are the used symbols of `v`, with their counts. -/
def used (d v : Scratch) (k : UInt16) : Prop :=
  asked d ∧ v.count = d.count ∧ v.symbolLen = d.symbolLen ∧ v.nodes.data.size = 512 ∧ Leaves (hist v.count) v.symbolLen.toNat k.toNat (sy v.nodes) ∧ ∀ x, x < v.symbolLen.toNat → cs v.nodes x = hist v.count (sy v.nodes x)
theorem used_of (t : ¬ (conv (v.nodes.data[(conv k : Int64).toInt.toNat]!) : UInt32) = 0) (E : ending { v with cTable := ct } k) (K : emptied d { v with cTable := ct }) (A : asked d) : used d v k := by
  rw [get32, at16u] at t
  exact ⟨A, K.1, K.2.1, E.1, E.2.done (A.by K).2 t, fun x hx => (E.2.1.own x hx).2⟩
theorem used.nums (U : used d v k) : 1 ≤ k.toNat ∧ k.toNat < v.symbolLen.toNat ∧ v.symbolLen.toNat ≤ 256 := U.2.2.2.2.1.size
theorem used.ints (U : used d v k) : (conv v.symbolLen : Int16).toInt = v.symbolLen.toNat ∧ (conv k : Int16).toInt = k.toNat ∧ (conv k - 1 : Int16).toInt = k.toNat - 1 ∧ (conv k - 2 : Int16).toInt = k.toNat - 2 ∧
    (conv v.symbolLen + 1 : Int16).toInt = v.symbolLen.toNat + 1 ∧ (conv v.symbolLen + conv k - 1 : Int16).toInt = v.symbolLen.toNat + k.toNat - 1 := by
  have N := U.nums
  have i1 := conv16_16i (x := v.symbolLen) (by omega); have i2 := conv16_16i (x := k) (by omega)
  have i3 : (conv v.symbolLen + conv k : Int16).toInt = v.symbolLen.toNat + k.toNat := by rw [add16, i1, i2] <;> rw [i1, i2] <;> omega
  refine ⟨i1, i2, ?_, ?_, ?_, ?_⟩
  · rw [back16, i2] <;> rw [i2] <;> omega
  · rw [sub16, i2, two16] <;> rw [i2, two16] <;> omega
  · rw [next16, i1] <;> rw [i1] <;> omega
  · rw [back16, i3] <;> rw [i3] <;> omega
/-- Where the first new node and its children are. -/
theorem used.idx (U : used d v k) (s : a.data.size = v.nodes.data.size) : (conv (conv v.symbolLen : Int16) : Int64).toInt < a.data.size ∧ (conv (conv k : Int16) : Int64).toInt < a.data.size ∧ (conv (conv k - 1 : Int16) : Int64).toInt < a.data.size := by
  have N := U.nums; have I := U.ints; have := U.2.2.2.1
  rw [conv16i_i, conv16i_i, conv16i_i, s]; omega
theorem used.low (U : used d v k) : 0 ≤ (conv (conv v.symbolLen : Int16) : Int64).toInt ∧ 0 ≤ (conv (conv k : Int16) : Int64).toInt ∧ 0 ≤ (conv (conv k - 1 : Int16) : Int64).toInt ∧ 0 ≤ (conv v.symbolLen : Int16).toInt := by
  have N := U.nums; have I := U.ints
  rw [conv16i_i, conv16i_i, conv16i_i]; omega
/-- The root, as another state has it. -/
theorem used.root (U : used d v0 k) (K : emptied d v) : (conv v0.symbolLen + conv k - 1 : Int16).toInt + 1 = v.symbolLen.toNat + k.toNat ∧ (conv v0.symbolLen : Int16).toInt = v.symbolLen.toNat := by
  have I := U.ints; have e : v.symbolLen = v0.symbolLen := K.2.1.trans U.2.2.1.symm
  rw [e]; omega
theorem used.count_le {i : Nat} (U : used d v k) (hi : i ≤ k.toNat) : cs v.nodes i ≤ 2 ^ 19 - 2 := by
  have N := U.nums
  obtain ⟨A, e1, e2, -, L, own⟩ := U
  have lt := L.lt i (by omega)
  rw [own i (by omega), e1]; exact A.le (by rw [← e2]; exact lt)
theorem used.sum {i j : Nat} (U : used d v k) (hi : i ≤ k.toNat) (hj : j ≤ k.toNat) (g : isCount (v.nodes.data[i]!) c1) (g' : isCount (v.nodes.data[j]!) c2) : (c1 + c2).toNat = cs v.nodes i + cs v.nodes j := by
  have h1 := U.count_le hi; have h2 := U.count_le hj
  have g : c1.toNat = cs v.nodes i := g; have g' : c2.toNat = cs v.nodes j := g'
  rw [UInt32.toNat_add, g, g']; show _ % 2 ^ 32 = _; omega
/-! ### The first new node -/
theorem filling_start (U : used d v k) (g1 : isCount (v.nodes.data[(conv (conv k : Int16) : Int64).toInt.toNat]!) c1) (g2 : isCount (v.nodes.data[(conv (conv k - 1 : Int16) : Int64).toInt.toNat]!) c2)
    (u1 : putCount (v.nodes.data[(conv (conv v.symbolLen : Int16) : Int64).toInt.toNat]!) w1 (c1 + c2)) (z1 : a1.data.size = v.nodes.data.size)
    (h1 : ∀ q : Nat, a1.data[q]! = if q = (conv (conv v.symbolLen : Int16) : Int64).toInt.toNat then w1 else v.nodes.data[q]!)
    (u2 : putParent (a1.data[(conv (conv k : Int16) : Int64).toInt.toNat]!) w2 (conv v.symbolLen)) (z2 : a2.data.size = a1.data.size)
    (h2 : ∀ q : Nat, a2.data[q]! = if q = (conv (conv k : Int16) : Int64).toInt.toNat then w2 else a1.data[q]!)
    (u3 : putParent (a2.data[(conv (conv k - 1 : Int16) : Int64).toInt.toNat]!) w3 (conv v.symbolLen)) (z3 : a3.data.size = a2.data.size)
    (h3 : ∀ q : Nat, a3.data[q]! = if q = (conv (conv k - 1 : Int16) : Int64).toInt.toNat then w3 else a2.data[q]!) :
    filling { v with cTable := ct, nodes := a3 } k (conv v.symbolLen + 1) (conv k - 2) (conv v.symbolLen) (conv v.symbolLen + 1) := by
  have N := U.nums
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := U.ints
  have e1 : (conv (conv k : Int16) : Int64).toInt.toNat = k.toNat := by rw [at16, i2]; rfl
  have e2 : (conv (conv k - 1 : Int16) : Int64).toInt.toNat = k.toNat - 1 := by rw [at16, i3]; omega
  have e3 : (conv (conv v.symbolLen : Int16) : Int64).toInt.toNat = v.symbolLen.toNat := by rw [at16, i1]; rfl
  obtain ⟨J1, J2, J3⟩ := joined u1 h1 u2 h2 u3 h3
  rw [e1] at g1; rw [e2] at g2
  have S := U.sum (Nat.le_refl _) (by omega) g1 g2
  refine ⟨by omega, by omega, by omega, Int.le_refl _, by rw [i5]; show _ ≤ (v.symbolLen.toNat : Int) + _; omega, ?_⟩
  show Growing (hist v.count) v.symbolLen.toNat k.toNat _ _ _ _ a3
  rw [i5, i4, i1, show ((v.symbolLen.toNat : Int) + 1).toNat = v.symbolLen.toNat + 1 by omega, show ((k.toNat : Int) - 2 + 1).toNat = k.toNat - 1 by omega, Int.toNat_natCast]
  exact Growing.first (a := v.nodes) (z3.trans (z2.trans (z1.trans U.2.2.2.1))) U.2.2.2.2.1 U.2.2.2.2.2 J1 (fun q => by rw [J2 q, e1, e2, i1]; rfl) (fun q => by rw [J3 q, e3, S])
theorem le16 (h : x ≤ y) : x.toInt ≤ y.toInt := Int16.le_iff_toInt_le.1 h
theorem gt16 (h : ¬ x ≤ y) : y.toInt < x.toInt := by rw [Int16.le_iff_toInt_le] at h; omega
theorem filling_at (F : filling v k m l n f) (U : used d v0 k) (K : emptied d v) (h : f ≤ conv v0.symbolLen + conv k - 1) : 0 ≤ (conv f : Int64).toInt ∧ (conv f : Int64).toInt < v.nodes.data.size := by
  have R := U.root K; have h := le16 h
  obtain ⟨f1, f2, f3, f4, f5, G⟩ := F
  have N := G.leaves.size; have z := G.size
  rw [conv16i_i]; omega
theorem filling_next (F : filling v k m l n f) (U : used d v0 k) (K : emptied d v) (h : f ≤ conv v0.symbolLen + conv k - 1) (u : putCount (v.nodes.data[(conv f : Int64).toInt.toNat]!) w 1073741824) (z : a.data.size = v.nodes.data.size) (hk : ∀ q : Nat, a.data[q]! = if q = (conv f : Int64).toInt.toNat then w else v.nodes.data[q]!) :
    ((conv v0.symbolLen + conv k - 1 : Int16).toInt + 1 - (f + 1).toInt).toNat < ((conv v0.symbolLen + conv k - 1 : Int16).toInt + 1 - f.toInt).toNat ∧ filling { v with nodes := a } k m l n (f + 1) := by
  have R := U.root K; have h := le16 h
  obtain ⟨f1, f2, f3, f4, f5, G⟩ := F
  have N := G.leaves.size
  have e := next16 (x := f) (by omega) (by omega)
  obtain ⟨C1, C2, C3⟩ := counted u hk
  refine ⟨by omega, f1, f2, f3, by omega, by rw [e]; show _ ≤ (v.symbolLen.toNat : Int) + _; omega, ?_⟩
  rw [e, show (f.toInt + 1).toNat = f.toInt.toNat + 1 by omega]
  exact G.fill (z.trans G.size) (by omega) C1 C2 fun q => by rw [C3, at16]; rfl
theorem growing_start (U : used d v0 k) (K : emptied d v) (F : filling v k m l n f) (h : ¬ f ≤ conv v0.symbolLen + conv k - 1) : growing v k m l n (conv v0.symbolLen + conv k - 1) := by
  have R := U.root K; have h := gt16 h
  obtain ⟨f1, f2, f3, f4, f5, G⟩ := F
  exact ⟨f1, f2, f3, R.1, by rw [show f.toInt.toNat = v.symbolLen.toNat + k.toNat by omega] at G; exact G⟩
/-! ### The other new nodes -/
theorem growing.nums (G : growing v k m l n r) : v.nodes.data.size = 512 ∧ 1 ≤ k.toNat ∧ k.toNat < v.symbolLen.toNat ∧ v.symbolLen.toNat ≤ 256 ∧ v.symbolLen.toNat < m.toInt ∧ m.toInt ≤ r.toInt + 1 ∧ r.toInt + 1 = v.symbolLen.toNat + k.toNat ∧
    -1 ≤ l.toInt ∧ l.toInt ≤ k.toNat ∧ v.symbolLen.toNat ≤ n.toInt ∧ n.toInt < m.toInt := by
  obtain ⟨g1, g2, g3, g4, G⟩ := G
  have N := G.leaves.size; have z := G.size; have L := G.low; have b := G.merging.built.bounds
  have := b.2.2.2.1 L.1; omega
theorem growing.at_l (G : growing v k m l n r) : -1 ≤ l.toInt ∧ l.toInt < v.nodes.data.size ∧ -1 ≤ n.toInt ∧ n.toInt < v.nodes.data.size := by have := G.nums; omega
theorem peek_front {j : Nat} (B : putCount 0 b 2147483648) (h : -1 ≤ x.toInt) (p : peeks a b x c) (e : (x.toInt + 1).toNat = j) : c.toNat = front (cs a) j := by
  have p : c.toNat = if x.toInt < 0 then nCount b else cs a x.toInt.toNat := p
  subst e; unfold front; rw [p]; by_cases t : x.toInt < 0
  · rw [ite_eq_left t, ite_eq_left (by omega), B.1]; rfl
  · rw [ite_eq_right t, ite_eq_right (by omega)]; congr 1; omega
theorem peek_at {j : Nat} (h : 0 ≤ x.toInt) (p : peeks a b x c) (e : x.toInt.toNat = j) : c.toNat = cs a j := by
  have p : c.toNat = if x.toInt < 0 then nCount b else cs a x.toInt.toNat := p
  rw [p, ite_eq_right (by omega), e]
/-- `x` and `y` are the two nodes that wait with the lowest counts, and `l'` and `n'` are what waits after them. -/
def picks (v : Scratch) (k : UInt16) (m l n r x y l' n' : Int16) : Prop :=
  growing v k m l n r ∧ m.toInt ≤ r.toInt ∧ 0 ≤ x.toInt ∧ 0 ≤ y.toInt ∧ -1 ≤ l'.toInt ∧ 0 ≤ n'.toInt ∧
    Picked (cs v.nodes) m.toInt.toNat (l.toInt + 1).toNat n.toInt.toNat x.toInt.toNat y.toInt.toNat (l'.toInt + 1).toNat n'.toInt.toNat
theorem picked_eq {c : Nat → Nat} {m s n a b s' n' a' b' s2 n2 : Nat} (P : Picked c m s n a b s' n') (h1 : a' = a) (h2 : b' = b) (h3 : s2 = s') (h4 : n2 = n') : Picked c m s n a' b' s2 n2 := by subst h1 h2 h3 h4; exact P
theorem growing.lt (G : growing v k m l n r) (h : m ≤ r) : m.toInt.toNat < v.symbolLen.toNat + k.toNat := by have := G.nums; have := le16 h; omega
theorem first_low (G : growing v k m l n r) (h : m ≤ r) (B : putCount 0 b 2147483648) (p1 : peeks v.nodes b l c1) (t1 : c1 < c2) (p2 : peeks v.nodes b n c2) (K : emptied d v) (A : asked d) :
    0 ≤ l.toInt ∧ -1 ≤ (l - 1).toInt ∧ (l - 1).toInt < v.nodes.data.size := by
  have N := G.nums
  rw [UInt32.lt_iff_toNat_lt, peek_front B G.2.1 p1 rfl, peek_at G.2.2.1 p2 rfl] at t1
  have s1 := ((G.2.2.2.2.pick (A.by K).2 (G.lt h)).1 t1).1
  have e := back16 (x := l) (by omega) (by omega); omega
theorem second_low (G : growing v k m l n r) : -1 ≤ (n + 1).toInt ∧ (n + 1).toInt < v.nodes.data.size := by
  have N := G.nums; have e := next16 (x := n) (by omega) (by omega); omega
theorem pick_ll (G : growing v k m l n r) (h : m ≤ r) (B : putCount 0 b 2147483648) (p1 : peeks v.nodes b l c1) (t1 : c1 < c2) (p2 : peeks v.nodes b n c2) (p3 : peeks v.nodes b (l - 1) c3) (t2 : c3 < c4) (p4 : peeks v.nodes b n c4) (K : emptied d v) (A : asked d) : picks v k m l n r l (l - 1) (l - 1 - 1) n := by
  have N := G.nums; have M := le16 h
  rw [UInt32.lt_iff_toNat_lt] at t1 t2
  rw [peek_front B G.2.1 p1 rfl, peek_at G.2.2.1 p2 rfl] at t1
  obtain ⟨s1, P1, P2⟩ := (G.2.2.2.2.pick (A.by K).2 (G.lt h)).1 t1
  have e := back16 (x := l) (by omega) (by omega)
  rw [peek_front (j := (l.toInt + 1).toNat - 1) B (by omega) p3 (by omega), peek_at G.2.2.1 p4 rfl] at t2
  obtain ⟨P, s2⟩ := P1 t2
  have e' := back16 (x := l - 1) (by omega) (by omega)
  exact ⟨G, M, by omega, by omega, by omega, by omega, picked_eq P (by omega) (by omega) (by omega) rfl⟩
theorem pick_ln (G : growing v k m l n r) (h : m ≤ r) (B : putCount 0 b 2147483648) (p1 : peeks v.nodes b l c1) (t1 : c1 < c2) (p2 : peeks v.nodes b n c2) (p3 : peeks v.nodes b (l - 1) c3) (t2 : ¬ c3 < c4) (p4 : peeks v.nodes b n c4) (K : emptied d v) (A : asked d) : picks v k m l n r l n (l - 1) (n + 1) := by
  have N := G.nums; have M := le16 h
  rw [UInt32.lt_iff_toNat_lt] at t1 t2
  rw [peek_front B G.2.1 p1 rfl, peek_at G.2.2.1 p2 rfl] at t1
  obtain ⟨s1, P1, P2⟩ := (G.2.2.2.2.pick (A.by K).2 (G.lt h)).1 t1
  have e := back16 (x := l) (by omega) (by omega)
  rw [peek_front (j := (l.toInt + 1).toNat - 1) B (by omega) p3 (by omega), peek_at G.2.2.1 p4 rfl] at t2
  have e' := next16 (x := n) (by omega) (by omega)
  exact ⟨G, M, by omega, by omega, by omega, by omega, picked_eq (P2 t2) (by omega) rfl (by omega) (by omega)⟩
theorem pick_nl (G : growing v k m l n r) (h : m ≤ r) (B : putCount 0 b 2147483648) (p4 : peeks v.nodes b (n + 1) c4) (t2 : c3 < c4) (p3 : peeks v.nodes b l c3) (p2 : peeks v.nodes b n c2) (t1 : ¬ c1 < c2) (p1 : peeks v.nodes b l c1) (K : emptied d v) (A : asked d) : picks v k m l n r n l (l - 1) (n + 1) := by
  have N := G.nums; have M := le16 h
  rw [UInt32.lt_iff_toNat_lt] at t1 t2
  rw [peek_front B G.2.1 p1 rfl, peek_at G.2.2.1 p2 rfl] at t1
  obtain ⟨P1, P2⟩ := (G.2.2.2.2.pick (A.by K).2 (G.lt h)).2 t1
  have e' := next16 (x := n) (by omega) (by omega)
  rw [peek_front B G.2.1 p3 rfl, peek_at (j := n.toInt.toNat + 1) (by omega) p4 (by omega)] at t2
  obtain ⟨P, s1⟩ := P1 t2
  have e := back16 (x := l) (by omega) (by omega)
  exact ⟨G, M, by omega, by omega, by omega, by omega, picked_eq P rfl (by omega) (by omega) (by omega)⟩
theorem pick_nn (G : growing v k m l n r) (h : m ≤ r) (B : putCount 0 b 2147483648) (p4 : peeks v.nodes b (n + 1) c4) (t2 : ¬ c3 < c4) (p3 : peeks v.nodes b l c3) (p2 : peeks v.nodes b n c2) (t1 : ¬ c1 < c2) (p1 : peeks v.nodes b l c1) (K : emptied d v) (A : asked d) : picks v k m l n r n (n + 1) l (n + 1 + 1) := by
  have N := G.nums; have M := le16 h
  rw [UInt32.lt_iff_toNat_lt] at t1 t2
  rw [peek_front B G.2.1 p1 rfl, peek_at G.2.2.1 p2 rfl] at t1
  obtain ⟨P1, P2⟩ := (G.2.2.2.2.pick (A.by K).2 (G.lt h)).2 t1
  have e' := next16 (x := n) (by omega) (by omega)
  rw [peek_front B G.2.1 p3 rfl, peek_at (j := n.toInt.toNat + 1) (by omega) p4 (by omega)] at t2
  have e := next16 (x := n + 1) (by omega) (by omega)
  exact ⟨G, M, by omega, by omega, by omega, by omega, picked_eq (P2 t2) rfl (by omega) rfl (by omega)⟩
theorem picks.nums (P : picks v k m l n r x y l' n') : 0 ≤ m.toInt ∧ m.toInt < 512 ∧ 0 ≤ x.toInt ∧ x.toInt < m.toInt ∧ 0 ≤ y.toInt ∧ y.toInt < m.toInt := by
  obtain ⟨G, M, x0, y0, l0, n0, P⟩ := P
  have N := G.nums; unfold Picked at P; omega
theorem picks.low (P : picks v k m l n r x y l' n') : 0 ≤ m.toInt ∧ 0 ≤ (conv m : Int64).toInt ∧ 0 ≤ (conv x : Int64).toInt ∧ 0 ≤ (conv y : Int64).toInt := by
  have := P.nums; rw [conv16i_i, conv16i_i, conv16i_i]; omega
theorem picks.idx (P : picks v k m l n r x y l' n') (s : a.data.size = v.nodes.data.size) : (conv m : Int64).toInt < a.data.size ∧ (conv x : Int64).toInt < a.data.size ∧ (conv y : Int64).toInt < a.data.size := by
  have := P.nums; have z := P.1.nums.1; rw [conv16i_i, conv16i_i, conv16i_i, s]; omega
theorem picks.less (P : picks v k m l n r x y l' n') : (r.toInt + 1 - (m + 1).toInt).toNat < (r.toInt + 1 - m.toInt).toNat := by
  have := P.nums; have M := P.2.1; have e := next16 (x := m) (by omega) (by omega); omega
theorem grown (A : asked d) (K : emptied d v) (P : picks v k m l n r x y l' n') (g1 : isCount (v.nodes.data[(conv x : Int64).toInt.toNat]!) c1) (g2 : isCount (v.nodes.data[(conv y : Int64).toInt.toNat]!) c2)
    (u1 : putCount (v.nodes.data[(conv m : Int64).toInt.toNat]!) w1 (c1 + c2)) (z1 : a1.data.size = v.nodes.data.size) (h1 : ∀ q : Nat, a1.data[q]! = if q = (conv m : Int64).toInt.toNat then w1 else v.nodes.data[q]!)
    (u2 : putParent (a1.data[(conv x : Int64).toInt.toNat]!) w2 m) (z2 : a2.data.size = a1.data.size) (h2 : ∀ q : Nat, a2.data[q]! = if q = (conv x : Int64).toInt.toNat then w2 else a1.data[q]!)
    (u3 : putParent (a2.data[(conv y : Int64).toInt.toNat]!) w3 m) (z3 : a3.data.size = a2.data.size) (h3 : ∀ q : Nat, a3.data[q]! = if q = (conv y : Int64).toInt.toNat then w3 else a2.data[q]!) :
    growing { v with nodes := a3 } k (m + 1) l' n' r := by
  have B := P.nums
  obtain ⟨J1, J2, J3⟩ := joined u1 h1 u2 h2 u3 h3
  obtain ⟨G, M, x0, y0, l0, n0, P⟩ := P
  have N := G.nums
  obtain ⟨-, -, -, R, G⟩ := G
  have O := G.merging.open_le; have T := G.leaves.sum (A.by K).2
  have g1 : c1.toNat = cs v.nodes x.toInt.toNat := by rw [at16] at g1; exact g1
  have g2 : c2.toNat = cs v.nodes y.toInt.toNat := by rw [at16] at g2; exact g2
  have o1 := O x.toInt.toNat (by unfold Picked at P; omega)
  have o2 := O y.toInt.toNat (by unfold Picked at P; omega)
  have S : (c1 + c2).toNat = cs v.nodes x.toInt.toNat + cs v.nodes y.toInt.toNat := by rw [UInt32.toNat_add, g1, g2]; show _ % 2 ^ 32 = _; omega
  have e := next16 (x := m) (by omega) (by omega)
  refine ⟨by omega, l0, n0, R, ?_⟩
  rw [e, show (m.toInt + 1).toNat = m.toInt.toNat + 1 by omega]
  exact G.step P (by omega) (z3.trans (z2.trans (z1.trans G.size))) J1 (fun q => by rw [J2, at16, at16]) (fun q => by rw [J3, at16, S])
end treego
