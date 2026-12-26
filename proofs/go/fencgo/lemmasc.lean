import fencgo.lemmass
/-! What fse's `compress` needs. -/
open Go2Lean Bridge Zstd.Written
namespace fencgo
abbrev pr (d : Scratch) : List Int := (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat
abbrev lg (d : Scratch) : Nat := d.actualTableLog.toNat
abbrev tab (d : Scratch) : Zstd.Enc.Table := ⟨fun i => (d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD i 0, fun i => (d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD i 0, fun _ => 0,
  fun i => (d.ct.stateTable.data.toList.map (·.toNat)).getD i 0⟩
variable {d : Scratch} {src p p' : Slice UInt8} {a b s s' : UInt16} {w w' : bitWriter} {i : Int64}
theorem ready.at (h : ready d) : Zstd.Fse.Valid (lg d) (pr d) ∧ d.ct.stateTable.data.size = 2 ^ lg d ∧ d.ct.symbolTT.data.size = 256 ∧ (tab d).For (lg d) (pr d) ∧ Starts (tab d) (lg d) (pr d) := h
theorem log_le (h : ready d) : lg d ≤ 9 ∧ 2 ^ lg d ≤ 512 := by
  have := h.at.1.log.2; exact ⟨this, Nat.pow_le_pow_right (n := 2) (by decide) this⟩
theorem byte_i (x : UInt8) : (conv x : Int64).toInt.toNat = x.toNat := by rw [conv8_i]; rfl
theorem tt_get {k : Nat} (h : k < d.ct.symbolTT.data.size) : (tab d).bits k = (d.ct.symbolTT.data[k]!).deltaNbBits.toNat ∧ (tab d).find k = (d.ct.symbolTT.data[k]!).deltaFindState.toInt := by
  simp [List.getD_eq_getElem?_getD, h]
theorem tt_idx (h : ready d) (x : UInt8) : 0 ≤ (conv x : Int64).toInt ∧ (conv x : Int64).toInt < d.ct.symbolTT.data.size := by
  have := x.toNat_lt; rw [conv8_i, h.at.2.2.1]; exact ⟨Int.natCast_nonneg _, by show (x.toNat : Int) < 256; omega⟩
theorem nats_get {k : Nat} (h : k < src.data.size) : (nats src).getD k 0 = (src.data[k]!).toNat := by simp [List.getD_eq_getElem?_getD, h]
theorem nats_mem {k : Nat} (h : k < src.data.size) : (src.data[k]!).toNat ∈ nats src := by
  rw [← nats_get h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]; exact List.getElem_mem _
theorem lands_of (h : ready d) (q : known d src) {k : Nat} (hk : k < src.data.size) : lands d.ct.stateTable d.ct.symbolTT.data[(conv src.data[k]! : Int64).toInt.toNat]! := by
  obtain ⟨m1, m2⟩ := (show Has (pr d) (nats src) from q) _ (nats_mem hk)
  obtain ⟨h1, h2, h3, h4, -⟩ := h.at.2.2.2.2 _ m1 m2
  have t := tt_get (d := d) (k := (src.data[k]!).toNat) (by rw [h.at.2.2.1]; exact (src.data[k]!).toNat_lt)
  have l := log_le h
  unfold lands; dsimp only
  rw [byte_i, ← t.1, ← t.2]
  exact ⟨h1, by omega, h3, by rw [h.at.2.1]; exact h4, by rw [h.at.2.1]; exact l.2⟩
theorem held_start (h : ready d) (q : known d src) {i j : Nat} {bw : bitWriter} (h2 : 2 ≤ src.data.size) (hi : i = src.data.size - 2) (hj : j = src.data.size - 1)
    (x : landed d.ct.stateTable d.ct.symbolTT.data[(conv src.data[i]! : Int64).toInt.toNat]! a) (y : landed d.ct.stateTable d.ct.symbolTT.data[(conv src.data[j]! : Int64).toInt.toNat]! b)
    (c0 : (bw.bitContainer.toNat : Int) = 0) (n0 : (bw.nBits.toNat : Int) = 0) (o : eq bw.out d.Out) : ∀ p : Slice UInt8, p.data.size = src.data.size - 2 → held d src p a b bw := by
  intro p hp
  have t (k : Nat) := tt_get (d := d) (k := (src.data[k]!).toNat) (by rw [h.at.2.2.1]; exact (src.data[k]!).toNat_lt)
  have l : (nats src).length = src.data.size := by simp
  unfold landed at x y; dsimp only at x y
  rw [byte_i, ← (t i).1, ← (t i).2, ← nats_get (by omega)] at x
  rw [byte_i, ← (t j).1, ← (t j).2, ← nats_get (by omega)] at y
  refine ⟨[], by rw [show bw.out = d.Out from o]; simp, ?_⟩
  have g := Held.start h.at.2.2.2.2 (show Has (pr d) (nats src) from q) (a := a.toNat) (b := b.toNat) (by omega) (by rw [x, l, hi]) (by rw [y, l, hj])
  rw [l, ← hp] at g
  rw [show bw.bitContainer.toNat = 0 by omega, show bw.nBits.toNat = 0 by omega]; exact g
theorem goes_of (h : ready d) (q : known d src) (g : held d src p a b w) (hp : pre p src) (k : Nat) (hk : k + 1 = p.data.size) (e : p.data[k]! = src.data[k]!) :
    goes d.ct.stateTable d.ct.symbolTT.data[(conv p.data[k]! : Int64).toInt.toNat]! b := by
  have l := log_le h
  have hs := hp.2
  obtain ⟨m1, m2⟩ := (show Has (pr d) (nats src) from q) _ (nats_mem (k := k) (by omega))
  obtain ⟨_, _, g⟩ := g
  obtain ⟨h1, h2, h3, -⟩ := h.at.2.2.2.1 _ _ m1 m2 g.b1 g.b2
  have t := tt_get (d := d) (k := (src.data[k]!).toNat) (by rw [h.at.2.2.1]; exact (src.data[k]!).toNat_lt)
  unfold goes; dsimp only
  rw [e, byte_i, ← t.1, ← t.2, h.at.2.1]
  exact ⟨by have : (tab d).out b.toNat _ ≤ 9 := Nat.le_trans h1 l.1; exact this, h2, h3, l.2⟩
end fencgo
