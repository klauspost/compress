import treego.lemmast
/-! What `buildCTableLog` needs when the tree is there: the lengths, and the codes. -/
open Go2Lean Bridge Zstd.Written
namespace treego
variable {d e v v0 : Scratch} {k p q : UInt16} {m l n r x : Int16} {a : Slice UInt64} {w : UInt64} {z z' y : UInt8} {i j : Int64} {ct T : Slice cTableEntry} {t t1 u : Slice UInt16}
theorem up16 {x : UInt16} (h : x.toNat ≤ 300) : (x + 1).toNat = x.toNat + 1 := by rw [UInt16.toNat_add]; show (_ + 1) % 65536 = _; omega
/-! ### The lengths of the tree -/
theorem growing.at_root (G : growing v k m l n r) : 0 ≤ (conv r : Int64).toInt ∧ (conv r : Int64).toInt < v.nodes.data.size := by have := G.nums; rw [conv16i_i]; omega
theorem falling_start (A : asked d) (K : emptied d v) (G : growing v k m l n r) (h : ¬ m ≤ r) (g : putBits (v.nodes.data[(conv r : Int64).toInt.toNat]!) w 0) (s : a.data.size = v.nodes.data.size)
    (hk : ∀ q : Nat, a.data[q]! = if q = (conv r : Int64).toInt.toNat then w else v.nodes.data[q]!) : falling { v with nodes := a } k (r - 1) := by
  have N := G.nums; have h := gt16 h
  obtain ⟨C1, C2, C3⟩ := lengthened g hk
  obtain ⟨-, -, -, R, G⟩ := G
  have e := back16 (x := r) (by omega) (by omega)
  rw [show m.toInt.toNat = v.symbolLen.toNat + k.toNat by omega] at G
  have S := G.done (A.by K).2 (s.trans G.size) C1 C2 (by rw [C3, at16, ite_eq_left (by omega)]; rfl)
  refine ⟨by rw [e]; show (v.symbolLen.toNat : Int) ≤ _; omega, by rw [e]; show _ < (v.symbolLen.toNat : Int) + _ - 1; omega, ?_⟩
  rw [e, show (r.toInt - 1 + 1).toNat = v.symbolLen.toNat + k.toNat - 1 by omega]; exact S
theorem falling_at (F : falling v k x) (U : used d v0 k) (K : emptied d v) (h : conv v0.symbolLen ≤ x) :
    v.symbolLen.toNat ≤ x.toInt ∧ 0 ≤ (conv x : Int64).toInt ∧ (conv x : Int64).toInt < v.nodes.data.size ∧ (x - 1).toInt.toNat < x.toInt.toNat ∧ (x - 1).toInt = x.toInt - 1 := by
  have h := le16 h; rw [(U.root K).2] at h
  have N := F.2.2.leaves.size; have s := F.2.2.size; have := F.2.1
  have e := back16 (x := x) (by omega) (by omega)
  rw [conv16i_i]; omega
theorem falling_parent (F : falling v k x) (U : used d v0 k) (K : emptied d v) (h : conv v0.symbolLen ≤ x) (g : isParent (v.nodes.data[(conv x : Int64).toInt.toNat]!) p) : (conv p : Int64).toInt < v.nodes.data.size := by
  have B := falling_at F U K h
  have g : p.toNat = pa v.nodes x.toInt.toNat := by rw [at16] at g; exact g
  have N := F.2.2.leaves.size; have s := F.2.2.size; have := F.2.1
  have u := F.2.2.up x.toInt.toNat (.inr (by omega))
  rw [conv16_i, g, s]; omega
theorem falling_next (F : falling v k x) (U : used d v0 k) (K : emptied d v) (h : conv v0.symbolLen ≤ x) (g : isParent (v.nodes.data[(conv x : Int64).toInt.toNat]!) p) (g' : isBits (v.nodes.data[(conv p : Int64).toInt.toNat]!) z) (c : putBits (v.nodes.data[(conv x : Int64).toInt.toNat]!) w (z + 1)) (s : a.data.size = v.nodes.data.size) (hk : ∀ q : Nat, a.data[q]! = if q = (conv x : Int64).toInt.toNat then w else v.nodes.data[q]!) : falling { v with nodes := a } k (x - 1) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := falling_at F U K h
  have g : p.toNat = pa v.nodes x.toInt.toNat := by rw [at16] at g; exact g
  have g' : z.toNat = bs v.nodes p.toNat := by rw [at_u16] at g'; exact g'
  obtain ⟨C1, C2, C3⟩ := lengthened c hk
  obtain ⟨-, f2, S⟩ := F
  have N := S.leaves.size
  have u := S.up x.toInt.toNat (.inr (by omega))
  have sm := S.small (x := x.toInt.toNat) (.inr (by omega)) (by omega)
  rw [← g, ← g'] at sm
  have z1 : (z + 1).toNat = z.toNat + 1 := by rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
  rw [show (x.toInt + 1).toNat = x.toInt.toNat + 1 by omega] at S
  refine ⟨by rw [b5]; show (v.symbolLen.toNat : Int) ≤ _; omega, by rw [b5]; show _ < (v.symbolLen.toNat : Int) + _ - 1; omega, ?_⟩
  rw [b5, show (x.toInt - 1 + 1).toNat = x.toInt.toNat by omega]
  exact S.inner (by omega) (by omega) (s.trans S.size) C1 C2 fun q => by rw [C3, at16, z1, g', g]
theorem landing_start (U : used d v0 k) (K : emptied d v) (F : falling v k x) (h : ¬ conv v0.symbolLen ≤ x) : landing v k 0 := by
  have h := gt16 h; rw [(U.root K).2] at h
  have S := F.2.2; have := F.1
  rw [show (x.toInt + 1).toNat = v.symbolLen.toNat by omega] at S
  exact ⟨Nat.zero_le _, S⟩
theorem landing_at (F : landing v k q) (h : q ≤ k) : (conv q : Int64).toInt < v.nodes.data.size ∧ q.toNat ≤ k.toNat ∧ (q + 1).toNat = q.toNat + 1 := by
  rw [UInt16.le_iff_toNat_le] at h
  have N := F.2.leaves.size
  rw [conv16_i, F.2.size, up16 (by omega)]; omega
theorem landing_less (F : landing v k q) (h : q ≤ k) : ((k.toNat : Int) + 1 - (q + 1).toNat).toNat < ((k.toNat : Int) + 1 - q.toNat).toNat := by have := landing_at F h; omega
theorem landing_parent (F : landing v k q) (h : q ≤ k) (g : isParent (v.nodes.data[(conv q : Int64).toInt.toNat]!) p) : (conv p : Int64).toInt < v.nodes.data.size := by
  have B := landing_at F h
  have g : p.toNat = pa v.nodes q.toNat := by rw [at_u16] at g; exact g
  have N := F.2.leaves.size; have u := F.2.up q.toNat (.inl B.2.1)
  rw [conv16_i, g, F.2.size]; omega
theorem landing_next (F : landing v k q) (h : q ≤ k) (g : isParent (v.nodes.data[(conv q : Int64).toInt.toNat]!) p) (g' : isBits (v.nodes.data[(conv p : Int64).toInt.toNat]!) z)
    (c : putBits (v.nodes.data[(conv q : Int64).toInt.toNat]!) w (z + 1)) (s : a.data.size = v.nodes.data.size) (hk : ∀ j : Nat, a.data[j]! = if j = (conv q : Int64).toInt.toNat then w else v.nodes.data[j]!) : landing { v with nodes := a } k (q + 1) := by
  obtain ⟨b1, b2, b3⟩ := landing_at F h
  have g : p.toNat = pa v.nodes q.toNat := by rw [at_u16] at g; exact g
  have g' : z.toNat = bs v.nodes p.toNat := by rw [at_u16] at g'; exact g'
  obtain ⟨C1, C2, C3⟩ := lengthened c hk
  obtain ⟨-, S⟩ := F
  have sm := S.small (x := q.toNat) (.inl b2) (S.up _ (.inl b2)).1
  rw [← g, ← g'] at sm
  have z1 : (z + 1).toNat = z.toNat + 1 := by rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
  refine ⟨by omega, ?_⟩
  rw [b3]; exact S.leaf b2 (s.trans S.size) C1 C2 fun j => by rw [C3, at_u16, z1, g', g]
theorem landed (F : landing v k q) (h : ¬ q ≤ k) : q.toNat = k.toNat + 1 := by rw [UInt16.le_iff_toNat_le] at h; have := F.1; omega
theorem uneven_of (A : asked d) (K : emptied d v) (F : landing v k q) (h : ¬ q ≤ k) : uneven v (conv k) := by
  have S := F.2; rw [landed F h] at S
  have N := S.leaves.size; have A := (A.by K).2; have f := S.filled
  refine ⟨S.size, A.2.2.2.2.2.1, A.2.2.2.2.2.2.1, by rw [conv16_i]; omega, by rw [conv16_i]; omega, ?_⟩
  rw [at_u16]; exact ⟨S.leaves.room A, f.1, f.2⟩
/-! ### What `setMaxHeight` leaves -/
theorem levelled_log (V : levelled e v i z) (K : emptied d e) (A : asked d) : z.toNat ≤ d.actualTableLog.toNat ∧ z.toNat ≤ 11 := by
  have a := V.2.1; have b := A.2.2.2.2.2.2.2.1; rw [K.2.2.1] at a; omega
theorem log_ok (h : 11 < z) (V : levelled e v i z) (K : emptied d e) (A : asked d) : False := by
  have := levelled_log V K A; rw [UInt8.lt_iff_toNat_lt, show (11 : UInt8).toNat = 11 from rfl] at h; omega
theorem coding_of (V : levelled e v i z) (K' : kept e v) (K : emptied d e) (A : asked d) : coding d { v with actualTableLog := z } := ⟨K'.1.trans K.1, K'.2.1.trans K.2.1, (levelled_log V K A).1⟩
theorem limited_of (V : levelled e v (conv k) z) (K' : kept e v) (F : landing e k q) (K : emptied d e) (A : asked d) : limited { v with actualTableLog := z } k := by
  have L := levelled_log V K A
  obtain ⟨R, -, V⟩ := V
  rw [at_u16] at V
  have E : sy v.nodes = sy e.nodes := funext fun x => (R.2 x).2
  refine ⟨R.1, ?_, ?_, V⟩
  · show Leaves (hist v.count) v.symbolLen.toNat k.toNat (sy v.nodes); rw [K'.1, K'.2.1, E]; exact F.2.leaves
  · have := V.range 0 (Nat.zero_le _); show 1 ≤ z.toNat ∧ z.toNat ≤ 11; omega
/-! ### The codes -/
theorem count_end (k : UInt16) : (conv k + 1 : Int64).toInt = k.toNat + 1 := by
  have := k.toNat_lt
  have o : (1 : Int64).toInt = 1 := rfl
  rw [add_ok, conv16_i, o]; rw [conv16_i, o]; omega
theorem used_at (h : i < conv k + 1) (h0 : 0 ≤ i.toInt) : i.toInt.toNat ≤ k.toNat ∧ (i + 1).toInt.toNat = i.toInt.toNat + 1 := by
  have := encgo.up_int h h0; rw [count_end] at this; omega
theorem used_end (h : ¬ i < conv k + 1) (h0 : 0 ≤ i.toInt) (h1 : i.toInt ≤ (conv k + 1 : Int64).toInt ∨ i.toInt = 0) : i.toInt.toNat = k.toNat + 1 := by
  rw [Int64.lt_iff_toInt_lt] at h; rw [count_end] at h h1; omega
theorem limited.at (M : limited v k) (h : i < conv k + 1) (h0 : 0 ≤ i.toInt) : i.toInt < v.nodes.data.size := by have := used_at h h0; have N := M.leaves.size; rw [M.size]; omega
theorem zeros {n j : Nat} {hs} : (Slice.ofList (List.replicate n (0 : UInt16)) hs).data[j]! = 0 := by
  show (List.replicate n (0 : UInt16)).toArray[j]! = _
  rw [getElem!_def, List.getElem?_toArray, List.getElem?_replicate]; by_cases c : j < n
  · rw [ite_eq_left c]
  · rw [ite_eq_right c]; rfl
theorem ranking_start {hs} : ranking v (Slice.ofList (List.replicate 12 (0 : UInt16)) hs) 0 := ⟨rfl, fun w _ => by rw [zeros]; rfl⟩
theorem limited.bits (M : limited v k) (h : i < conv k + 1) (h0 : 0 ≤ i.toInt) (g : isBits (v.nodes.data[i.toInt.toNat]!) z) : z.toNat = bs v.nodes i.toInt.toNat ∧ z.toNat ≤ 11 := by
  have g : z.toNat = bs v.nodes i.toInt.toNat := g
  have := M.filled.range _ (used_at h h0).1; have := M.log; omega
theorem ranking_at (M : limited v k) (R : ranking v t j) (h : i < conv k + 1) (h0 : 0 ≤ i.toInt) (g : isBits (v.nodes.data[i.toInt.toNat]!) z) : (conv z : Int64).toInt < t.data.size := by
  have := M.bits h h0 g; rw [conv8_i, R.1]; omega
theorem ranking_next (M : limited v k) (R : ranking v t i) (h : i < conv k + 1) (h0 : 0 ≤ i.toInt) (g : isBits (v.nodes.data[i.toInt.toNat]!) z) (s : t1.data.size = t.data.size)
    (hk : ∀ q : Nat, t1.data[q]! = if q = (conv z : Int64).toInt.toNat then t.data[(conv z : Int64).toInt.toNat]! + 1 else t.data[q]!) : ranking v t1 (i + 1) := by
  obtain ⟨b1, b2⟩ := M.bits h h0 g; have b := used_at h h0; have N := M.leaves.size
  refine ⟨s.trans R.1, fun w hw => ?_⟩
  have T := R.2 w hw
  have le : upto (fun x => if bs v.nodes x = w then 1 else 0) i.toInt.toNat ≤ i.toInt.toNat * 1 := upto_le fun j _ => by show (if _ then _ else _) ≤ 1; split <;> omega
  rw [hk, at_u8, b.2]
  show _ = upto _ _ + if bs v.nodes i.toInt.toNat = w then 1 else 0
  by_cases c : w = z.toNat
  · rw [ite_eq_left c, ← c, up16 (by omega), T, ite_eq_left (by omega)]
  · rw [ite_eq_right c, T, ite_eq_right (by omega)]; rfl
theorem starting_start {hs} : starting { v with actualTableLog := z } k (Slice.ofList (List.replicate 16 (0 : UInt16)) hs) z 0 := ⟨rfl, Starting.start⟩
theorem pos8 (h : 0 < z) : 1 ≤ z.toNat := by rw [UInt8.lt_iff_toNat_lt] at h; exact h
theorem starting_at (M : limited v k) (S : starting v k t z q) : (conv z : Int64).toInt < t.data.size ∧ z.toNat ≤ 11 := by have := S.2.le; have := M.log; rw [conv8_i, S.1]; omega
theorem starting_at' (M : limited v k) (S : starting v k t z q) (R : ranking v u i) : (conv z : Int64).toInt < u.data.size := by have := starting_at M S; rw [conv8_i, R.1]; omega
theorem starting_less (h : 0 < z) : ((z - 1).toNat : Int).toNat < (z.toNat : Int).toNat := by have := pos8 h; rw [sub8_nat (show 1 ≤ _ by omega)]; show ((z.toNat - 1 : Nat) : Int).toNat < _; omega
theorem half16 (x : UInt16) : (x >>> 1).toNat = x.toNat / 2 := by rw [UInt16.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
theorem starting_next (M : limited v k) (S : starting v k t z q) (h : 0 < z) (R : ranking v u i) (e : ¬ i < conv k + 1) (e0 : 0 ≤ i.toInt) (e1 : i.toInt ≤ (conv k + 1 : Int64).toInt ∨ i.toInt = 0)
    (s : t1.data.size = t.data.size) (hk : ∀ j : Nat, t1.data[j]! = if j = (conv z : Int64).toInt.toNat then q else t.data[j]!) : starting v k t1 (z - 1) ((q + u.data[(conv z : Int64).toInt.toNat]!) >>> 1) := by
  have b := (starting_at M S).2; have p := pos8 h; have N := M.leaves.size
  have sm := S.2.small M.filled
  have c := R.2 z.toNat (by omega)
  rw [used_end e e0 e1] at c
  have le : upto (fun x => if bs v.nodes x = z.toNat then 1 else 0) (k.toNat + 1) ≤ (k.toNat + 1) * 1 := upto_le fun j _ => by show (if _ then _ else _) ≤ 1; split <;> omega
  have pw : 2 ^ z.toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) b
  refine ⟨s.trans S.1, ?_⟩
  have z1 : (z - 1).toNat = z.toNat - 1 := sub8_nat (show 1 ≤ _ from p)
  rw [half16, at_u8, UInt16.toNat_add, c, z1, Nat.mod_eq_of_lt (by omega)]
  exact S.2.next M.filled p fun l => by rw [hk, at_u8]; split <;> rfl
theorem started_of (S : starting v k t z q) (h : ¬ 0 < z) : started v k t := by
  rw [UInt8.lt_iff_toNat_lt, show (0 : UInt8).toNat = 0 from rfl] at h
  exact ⟨S.1, fun l h1 h2 => S.2.behind l (by omega) h2⟩
theorem zero_len (T : Slice cTableEntry) : Int64.toInt 0 ≤ T.len.toInt := by rw [len_int]; exact Int.natCast_nonneg _
/-- The lengths in a table. -/
abbrev lens (T : Slice cTableEntry) : List Nat := T.data.toList.map fun p => p.nBits.toNat
theorem lens_at (T : Slice cTableEntry) (j : Nat) : (lens T).getD j 0 = (T.data[j]!).nBits.toNat := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, getElem!_def]; cases T.data[j]? <;> rfl
theorem vals_at (T : Slice cTableEntry) (j : Nat) : (T.data.toList.map fun p => p.val.toNat).getD j 0 = (T.data[j]!).val.toNat := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, getElem!_def]; cases T.data[j]? <;> rfl
theorem lens_len (T : Slice cTableEntry) : (lens T).length = T.data.size := by rw [List.length_map, Array.length_toList]
theorem list_eq {l l' : List Nat} (h : l.length = l'.length) (e : ∀ j, l.getD j 0 = l'.getD j 0) : l = l' :=
  List.ext_getElem h fun j a b => by have := e j; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] at this; exact this
theorem given_start (K' : kept e v) (K : emptied d e) : given { v with actualTableLog := z } 0 := by
  refine ⟨?_, ?_⟩
  · show v.cTable.data.size = v.symbolLen.toNat; rw [K'.2.2.2, K'.2.1, K.2.1]; exact K.2.2.2.1
  · show Given _ _ _ 0 (lens v.cTable)
    rw [show lens v.cTable = List.replicate v.cTable.data.size 0 from list_eq (by rw [lens_len, List.length_replicate]) fun j => by
      rw [lens_at, K'.2.2.2, K.2.2.2.2 j, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl]
    exact Given.start
theorem coding.table (C : coding d v) : coding d { v with cTable := ct } := C
theorem limited.table (M : limited v k) : limited { v with cTable := ct } k := M
theorem started.table (S : started v k t) : started { v with cTable := ct } k t := S
theorem given_at (M : limited v k) (G : given v j) (h : i < conv k + 1) (h0 : 0 ≤ i.toInt) (g : isSymbol (v.nodes.data[i.toInt.toNat]!) z) : (conv z : Int64).toInt < v.cTable.data.size := by
  have g : z.toNat = sy v.nodes i.toInt.toNat := g
  have := M.leaves.lt i.toInt.toNat (by have := used_at h h0; have := M.leaves.size; omega)
  rw [conv8_i, G.1, g]; omega
theorem given_next (M : limited v k) (G : given v i) (h : i < conv k + 1) (h0 : 0 ≤ i.toInt) (g : isSymbol (v.nodes.data[i.toInt.toNat]!) z) (g' : isBits (v.nodes.data[i.toInt.toNat]!) y) (s : ct.data.size = v.cTable.data.size)
    (hk : ∀ q : Nat, ct.data[q]! = if q = (conv z : Int64).toInt.toNat then { val := (v.cTable.data[(conv z : Int64).toInt.toNat]!).val, nBits := y } else v.cTable.data[q]!) : given { v with cTable := ct } (i + 1) := by
  have g1 : z.toNat = sy v.nodes i.toInt.toNat := g
  have g2 : y.toNat = bs v.nodes i.toInt.toNat := g'
  have b := used_at h h0; have N := M.leaves.size
  have lt := given_at M G h h0 g
  rw [conv8_i] at lt
  refine ⟨s.trans G.1, ?_⟩
  show Given _ _ _ _ (lens ct)
  have e : lens ct = (lens v.cTable).set (sy v.nodes i.toInt.toNat) (bs v.nodes i.toInt.toNat) := list_eq (by rw [List.length_set, lens_len, lens_len, s]) fun j => by
    rw [lens_at, hk, at_u8, List.getD_eq_getElem?_getD, List.getElem?_set, lens_len]
    by_cases c : j = z.toNat
    · rw [ite_eq_left c, ite_eq_left (by omega), ite_eq_left (by omega)]; exact g2
    · rw [ite_eq_right c, ite_eq_right (by omega), ← List.getD_eq_getElem?_getD, lens_at]
  rw [e, b.2]
  exact G.2.step (by rw [lens_len]; omega) fun p hp => M.leaves.inj p _ hp (by omega)
theorem valued_start (S : started v k t) (G : given v i) (e : ¬ i < conv k + 1) (e0 : 0 ≤ i.toInt) (e1 : i.toInt ≤ (conv k + 1 : Int64).toInt ∨ i.toInt = 0) : valued v k v.cTable t 0 := by
  have G' := G.2; rw [used_end e e0 e1] at G'
  exact ⟨S.1, G.1, rfl, fun _ => rfl, G', Valued.start S.2 G'⟩
theorem valued.last (A : asked d) (C : coding d v) : hist v.count (v.symbolLen.toNat - 1) ≠ 0 := by rw [C.1, C.2.1]; exact A.2.2.2.1
theorem valued.complete (A : asked d) (C : coding d v) (M : limited v k) (V : valued v k T t j) : Complete v.actualTableLog.toNat (lens T) :=
  Limited.complete M (valued.last A C) V.2.2.2.2.1 (by rw [lens_len]; exact V.2.1)
theorem valued.at (V : valued v k T t i) (h : j < T.len) (h0 : 0 ≤ j.toInt) (l : (T.data.size : Int) = T.len.toInt) : j.toInt < T.data.size ∧ j.toInt < v.cTable.data.size := by
  have := encgo.up_int h h0; rw [V.2.2.1]; omega
theorem and15 (x : UInt8) : (x &&& 15).toNat = x.toNat % 16 := by rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
theorem valued.val (V : valued v k T t i) : (conv (z &&& 15) : Int64).toInt < t.data.size := by rw [conv8_i, and15, V.1]; omega
theorem valued_next (A : asked d) (C : coding d v) (M : limited v k) (V : valued v k T t j) (h : j < T.len) (h0 : 0 ≤ j.toInt) (l : (T.data.size : Int) = T.len.toInt) (s : ct.data.size = v.cTable.data.size)
    (hk : ∀ q : Nat, ct.data[q]! = if q = j.toInt.toNat then { val := t.data[(conv ((T.data[j.toInt.toNat]!).nBits &&& 15) : Int64).toInt.toNat]!, nBits := (v.cTable.data[j.toInt.toNat]!).nBits } else v.cTable.data[q]!)
    (s' : t1.data.size = t.data.size) (hk' : ∀ q : Nat, t1.data[q]! = if q = (conv ((T.data[j.toInt.toNat]!).nBits &&& 15) : Int64).toInt.toNat then t.data[(conv ((T.data[j.toInt.toNat]!).nBits &&& 15) : Int64).toInt.toNat]! + 1 else t.data[q]!) :
    valued { v with cTable := ct } k T t1 (j + 1) := by
  have b := encgo.up_int h h0; have a := V.at h h0 l
  have W := valued.complete A C M V
  obtain ⟨V1, V2, V3, V4, V5, V6⟩ := V
  have hn : j.toInt.toNat < (lens T).length := by rw [lens_len]; omega
  have L := M.log
  have le : (T.data[j.toInt.toNat]!).nBits.toNat ≤ 11 := by
    have : (lens T).getD j.toInt.toNat 0 ≤ v.actualTableLog.toNat := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; exact W.2.2.1 _ (List.getElem_mem _)
    rw [lens_at] at this; omega
  have ix : (conv ((T.data[j.toInt.toNat]!).nBits &&& 15) : Int64).toInt.toNat = (lens T).getD j.toInt.toNat 0 := by rw [at_u8, and15, lens_at]; omega
  rw [ix] at hk hk'
  refine ⟨s'.trans V1, V2, s.trans V3, fun q => ?_, V5, ?_⟩
  · show (ct.data[q]!).nBits = _
    rw [hk]; by_cases c : q = j.toInt.toNat
    · rw [ite_eq_left c, c]; exact V4 _
    · rw [ite_eq_right c]; exact V4 _
  · rw [show (j + 1).toInt.toNat = j.toInt.toNat + 1 by omega]
    refine V6.step W hn (fun l h1 h2 => ?_) fun x => ?_
    · rw [hk']; by_cases c : l = (lens T).getD j.toInt.toNat 0
      · rw [ite_eq_left c, ite_eq_left c, ← c]
        have g : (t.data[(lens T).getD j.toInt.toNat 0]!).toNat < 2 ^ (lens T).getD j.toInt.toNat 0 := (V6.code W hn (show (lens T).getD j.toInt.toNat 0 ≠ 0 by omega)).2.1
        rw [← c] at g
        have p : 2 ^ l ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [UInt16.toNat_add]; show (_ + 1) % 65536 = _; omega
      · rw [ite_eq_right c, ite_eq_right c]
    · show ((ct.data[x]!).val).toNat = _
      rw [hk]; by_cases c : x = j.toInt.toNat
      · rw [ite_eq_left c, ite_eq_left c]
      · rw [ite_eq_right c, ite_eq_right c]
theorem coded_of (A : asked d) (C : coding d v) (M : limited v k) (V : valued v k T t j) (h : ¬ j < T.len) (h1 : j.toInt ≤ T.len.toInt) (l : (T.data.size : Int) = T.len.toInt) : coded v := by
  obtain ⟨V1, V2, V3, V4, V5, V6⟩ := V
  have e : lens T = lens v.cTable := list_eq (by rw [lens_len, lens_len, V3]) fun j => by rw [lens_at, lens_at, V4]
  rw [Int64.lt_iff_toInt_lt] at h
  rw [show j.toInt.toNat = v.symbolLen.toNat by omega] at V6
  change Given _ _ _ _ (lens T) at V5; change Valued _ (lens T) _ _ _ at V6
  rw [e] at V5 V6
  refine Limited.coded M (valued.last A C) V5 (by rw [lens_len]; omega) (val := fun l => (t.data[l]!).toNat) ?_
  rw [show (fun x => (v.cTable.data.toList.map fun p => p.val.toNat).getD x 0) = fun x => (v.cTable.data[x]!).val.toNat from funext fun x => vals_at _ x]; exact V6
end treego
