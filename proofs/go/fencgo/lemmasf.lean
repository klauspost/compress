import fencgo.lemmasc
import Bridge.Slice
/-! What the loops of fse's `compress` need. -/
open Go2Lean Bridge Zstd.Written
namespace fencgo
variable {d : Scratch} {src p p' : Slice UInt8} {a b b' v v' : UInt16} {w w' w1 w2 : bitWriter} {n : Nat}
/-- `held`, for the first `n` symbols of `src`. -/
def heldN (d : Scratch) (src : Slice UInt8) (n : Nat) (a b : UInt16) (w : bitWriter) : Prop :=
  ∃ l, nats w.out = nats d.Out ++ l ∧ Midway (lg d) (pr d) (nats src) n a.toNat b.toNat ⟨w.bitContainer.toNat, w.nBits.toNat, l⟩
theorem held.toN (h : held d src p a b w) : heldN d src p.data.size a b w := h
theorem heldN.held (h : heldN d src n a b w) (e : p.data.size = n) : held d src p a b w := by subst e; exact h
theorem halfway.toN {i : Int64} (h : halfway d src i a b w) : heldN d src i.toInt.toNat a b w := h
theorem heldN.halfway {i : Int64} (h : heldN d src n a b w) (e : i.toInt.toNat = n) : halfway d src i a b w := by subst e; exact h
theorem pre.at (h : pre p src) {k : Nat} (hk : k < p.data.size) : p.data[k]! = src.data[k]! := by
  have l := h.2
  have e := congrArg (fun x : List Nat => x.getD k 0) (show nats p = (nats src).take p.data.size from h.1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true] at e
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, nats_get hk, nats_get (by omega)] at e
  exact UInt8.toNat_inj.1 e
theorem pre_self : pre src src := ⟨(List.take_of_length_le (by simp)).symm, Nat.le_refl _⟩
theorem pre_of {i : Int64} {y : Int} {n : Nat} (h : pre p src) (e : (p'.data.size : Int) = i.toInt - y) (hi : i.toInt ≤ p.data.size) (f : ∀ k : Nat, k < p'.data.size → p'.data[k]! = p.data[n + k]!) (hy : y = 0) (hn : n = 0) : pre p' src := by
  subst hy hn
  have l := h.2
  refine ⟨List.ext_getElem (by simp; omega) fun k h1 h2 => ?_, by omega⟩
  have hk : k < p'.data.size := by simpa using h1
  have q := f k hk
  rw [Nat.zero_add, h.at (by omega), getElem!_pos p'.data k hk, getElem!_pos src.data k (by omega)] at q
  simp [q]
theorem heldN.goes (h : ready d) (q : known d src) (hp : pre p src) (g : heldN d src n a b w) {i : Int64} (h0 : 0 ≤ i.toInt) (hi : i.toInt + 1 = n) (hn : n ≤ p.data.size) :
    goes d.ct.stateTable d.ct.symbolTT.data[(conv p.data[i.toInt.toNat]! : Int64).toInt.toNat]! b := by
  have l := log_le h
  have hs := hp.2
  obtain ⟨m1, m2⟩ := (show Has (pr d) (nats src) from q) _ (nats_mem (k := i.toInt.toNat) (by omega))
  obtain ⟨_, _, g⟩ := g
  obtain ⟨h1, h2, h3, -⟩ := h.at.2.2.2.1.1 _ _ m1 m2 g.b1 g.b2
  have t := tt_get (d := d) (k := (src.data[i.toInt.toNat]!).toNat) (by rw [h.at.2.2.1]; exact (src.data[i.toInt.toNat]!).toNat_lt)
  unfold fencgo.goes; dsimp only
  rw [hp.at (by omega), at_u8, ← t.1, ← t.2, h.at.2.1]
  exact ⟨by have : (tab d).out b.toNat _ ≤ 9 := Nat.le_trans h1 l.1; exact this, h2, h3, l.2⟩
/-- One more symbol. -/
theorem heldN.step (h : ready d) (q : known d src) (hp : pre p src) (g : heldN d src n a b w) {i : Int64} (o : gone d.ct.stateTable d.ct.symbolTT.data[(conv p.data[i.toInt.toNat]! : Int64).toInt.toNat]! b b' w w')
    (h0 : 0 ≤ i.toInt) (hi : i.toInt + 1 = n) (hn : n ≤ p.data.size) : heldN d src i.toInt.toNat b' a w' ∧ (w'.nBits.toNat : Int) ≤ w.nBits.toNat + d.actualTableLog.toNat := by
  have l := log_le h
  have hs := hp.2
  have k : (nats src).length = src.data.size := by simp
  have t := tt_get (d := d) (k := (src.data[i.toInt.toNat]!).toNat) (by rw [h.at.2.2.1]; exact (src.data[i.toInt.toNat]!).toNat_lt)
  obtain ⟨m1, m2⟩ := (show Has (pr d) (nats src) from q) _ (nats_mem (k := i.toInt.toNat) (by omega))
  obtain ⟨x, e, g⟩ := g
  obtain ⟨h1, -⟩ := h.at.2.2.2.1.1 _ _ m1 m2 g.b1 g.b2
  unfold gone at o; dsimp only at o
  rw [hp.at (by omega), at_u8, ← t.1, ← t.2] at o
  obtain ⟨o1, o2, o3, o4⟩ := o
  dsimp only at o2 o3 o4
  have n1 : n - 1 = i.toInt.toNat := by omega
  have z := g.step (w' := ⟨w'.bitContainer.toNat, w'.nBits.toNat, x⟩) h.at.2.2.2.1 l.1 (show Has (pr d) (nats src) from q) (by omega) (by omega) ⟨rfl, by rw [n1, nats_get (by omega)]; exact o3, by rw [n1, nats_get (by omega)]; exact o4⟩
  rw [n1, nats_get (by omega)] at z
  refine ⟨⟨x, by rw [← e]; exact o2, ?_⟩, ?_⟩
  · rw [o1]; exact z
  · have : (tab d).out b.toNat _ ≤ d.actualTableLog.toNat := h1
    have o3 : w'.nBits.toNat = w.nBits.toNat + (tab d).out b.toNat _ := o3
    omega
/-- Some bits go to the output. -/
theorem heldN.move (g : heldN d src n a b w) (m : moved w w') : heldN d src n a b w' := by
  obtain ⟨x, e, g⟩ := g
  obtain ⟨l, h1, h2, h3, h4⟩ := m
  dsimp only at h1 h3 h4
  exact ⟨x ++ l, by rw [show nats w'.out = nats w.out ++ l from h1, e, List.append_assoc], g.move ⟨l, rfl, h2, h3, h4⟩⟩
theorem heldN.size (g : heldN d src n a b w) : (w.out.data.size : Int) ≤ d.Out.data.size + 2 * src.data.size := by
  obtain ⟨x, e, g⟩ := g
  have e := congrArg List.length e
  have s := g.short
  unfold Bits.at at s
  simp at e s
  omega
theorem heldN_start (h : ready d) (q : known d src) {i j : Int64} (h2 : 2 ≤ src.data.size) (hi : i.toInt = src.data.size - 2) (hj : j.toInt = src.data.size - 1)
    (x : landed d.ct.stateTable d.ct.symbolTT.data[(conv src.data[i.toInt.toNat]! : Int64).toInt.toNat]! a) (y : landed d.ct.stateTable d.ct.symbolTT.data[(conv src.data[j.toInt.toNat]! : Int64).toInt.toNat]! b)
    (c0 : (w.bitContainer.toNat : Int) = 0) (n0 : (w.nBits.toNat : Int) = 0) (o : eq w.out d.Out) : heldN d src i.toInt.toNat a b w := by
  have hs := src.size_lt
  have z : (Array.replicate i.toInt.toNat (0 : UInt8)).size = i.toInt.toNat := Array.size_replicate
  have g := held_start h q (bw := w) (i := i.toInt.toNat) (j := j.toInt.toNat) h2 (by omega) (by omega) x y c0 n0 o ⟨Array.replicate i.toInt.toNat 0, by rw [z]; omega⟩ (by show (Array.replicate i.toInt.toNat (0 : UInt8)).size = _; omega)
  have g := held.toN g
  rw [show Array.size _ = i.toInt.toNat from z] at g; exact g
theorem clean_zero (c0 : (w.bitContainer.toNat : Int) = 0) (n0 : (w.nBits.toNat : Int) = 0) : clean w := ⟨by omega, by rw [Int.ofNat.inj c0]; exact Nat.two_pow_pos _⟩
theorem lands_i (h : ready d) (q : known d src) {i : Int64} (h0 : 0 ≤ i.toInt) (hi : i.toInt < src.data.size) : lands d.ct.stateTable d.ct.symbolTT.data[(conv src.data[i.toInt.toNat]! : Int64).toInt.toNat]! :=
  lands_of h q (by omega)
theorem flushed.size {t : UInt8} (h : flushed w w' v t) : (8 * w'.out.data.size + w'.nBits.toNat : Int) = 8 * w.out.data.size + w.nBits.toNat + t.toNat := by
  obtain ⟨z, ⟨x, y, ⟨l, h1, h2, h3, h4⟩, ⟨k1, k2, k3⟩, ⟨m, n1, n2, n3, n4⟩⟩, e⟩ := h
  subst e
  dsimp only at *
  have h1 := congrArg List.length h1
  have k1 := congrArg List.length k1
  have n1 := congrArg List.length n1
  simp at h1 k1 n1
  omega
/-- The same, for what is behind `d.Out`. -/
theorem flushed.then {t : UInt8} {o x : List Nat} (h : flushed w w' v t) (e : nats w.out = o ++ x) : ∃ y, nats w'.out = o ++ y ∧ Bits.Then ⟨w.bitContainer.toNat, w.nBits.toNat, x⟩ v.toNat t.toNat ⟨w'.bitContainer.toNat, w'.nBits.toNat, y⟩ := by
  obtain ⟨z, ⟨x1, y1, ⟨l, h1, h2, h3, h4⟩, ⟨k1, k2, k3⟩, ⟨m, n1, n2, n3, n4⟩⟩, rfl⟩ := h
  dsimp only at *
  refine ⟨x ++ l ++ m, ?_, ⟨x1.c, x1.nb, x ++ l⟩, ⟨y1.c, y1.nb, x ++ l⟩, ⟨l, rfl, h2, h3, h4⟩, ⟨rfl, k2, k3⟩, ⟨m, rfl, n2, n3, n4⟩⟩
  rw [show nats w'.out = y1.out ++ m from n1, k1, h1, show w.out.data.toList.map (·.toNat) = o ++ x from e]; simp
theorem coded_of {o : Slice UInt8} (g : heldN d src n a b w) (n0 : n = 0) (h1 : flushed w w1 b d.actualTableLog) (h2 : flushed w1 w2 a d.actualTableLog) (h3 : closed w2 o) : coded d src o := by
  subst n0
  obtain ⟨x, e, g⟩ := g
  obtain ⟨y, e1, h1⟩ := h1.then e
  obtain ⟨z, e2, h2⟩ := h2.then e1
  exact ⟨z ++ bytes (put w2.bitContainer.toNat w2.nBits.toNat 1 1) ((w2.nBits.toNat + 8) / 8), by show nats o = _; rw [show nats o = nats w2.out ++ _ from h3, e2, List.append_assoc], g.close h1 h2 rfl⟩
theorem sub_small {a b : Int64} (h1 : -4000000000 ≤ a.toInt) (h2 : a.toInt ≤ 4000000000) (h3 : 0 ≤ b.toInt) (h4 : b.toInt ≤ 4) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega
/-- The places at the end of `p`. -/
theorem ends (h : (p.data.size : Int) < 1073741824) : p.len.toInt = p.data.size ∧ (p.len - 1).toInt = p.data.size - 1 ∧ (p.len - 2).toInt = p.data.size - 2 ∧ (p.len - 3).toInt = p.data.size - 3 ∧ (p.len - 4).toInt = p.data.size - 4 := by
  have l := len_int p
  have h1 : Int64.toInt 1 = 1 := rfl
  have h2 : Int64.toInt 2 = 2 := rfl
  have h3 : Int64.toInt 3 = 3 := rfl
  have h4 : Int64.toInt 4 = 4 := rfl
  refine ⟨l, ?_, ?_, ?_, ?_⟩ <;> rw [sub_small] <;> omega
theorem ends_pre (hp : pre p src) (h : (src.data.size : Int) < 1073741824) : p.data.size ≤ src.data.size ∧ p.len.toInt = p.data.size ∧ (p.len - 1).toInt = p.data.size - 1 ∧ (p.len - 2).toInt = p.data.size - 2 ∧
    (p.len - 3).toInt = p.data.size - 3 ∧ (p.len - 4).toInt = p.data.size - 4 := ⟨hp.2, ends (Int.lt_of_le_of_lt (Int.ofNat_le.2 hp.2) h)⟩
theorem ends2 {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < 1073741824) : (i - 1).toInt = i.toInt - 1 ∧ (i - 2).toInt = i.toInt - 2 := by
  have h1 : Int64.toInt 1 = 1 := rfl
  have h2 : Int64.toInt 2 = 2 := rfl
  refine ⟨?_, ?_⟩ <;> rw [sub_small] <;> omega
theorem four_le {x : Int} {n : Nat} (e : x = n) (h : 4 ≤ x) : 4 ≤ n := by omega
theorem none_left {x : Int} {n : Nat} (e : x = n) (h : ¬ 4 ≤ x) (m : n % 4 = 0) : Int.toNat (Int64.toInt 0) = n := by rw [show Int64.toInt 0 = 0 from rfl]; omega
theorem by4 {i : Int} {n : Nat} (h0 : 0 ≤ i) (h : i.tmod 4 = 0) (e : (n : Int) = i) : n % 4 = 0 := by
  rw [Int.tmod_eq_emod_of_nonneg h0] at h; omega
section
/-! The last four symbols of `p`, one lemma for each, so that no proof counts for itself. -/
variable (hr : ready d) (hk : known d src) (hp : pre p src) (h4 : 4 ≤ p.data.size)
include hr hk hp h4
theorem goes1 (e : (p.len - 1).toInt = p.data.size - 1) (g : heldN d src p.data.size a b w) : goes d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 1).toInt.toNat]! : Int64).toInt.toNat]! b :=
  g.goes hr hk hp (by omega) (by omega) (by omega)
theorem step1 (e : (p.len - 1).toInt = p.data.size - 1) (g : heldN d src p.data.size a b w) (o : gone d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 1).toInt.toNat]! : Int64).toInt.toNat]! b b' w w') :
    heldN d src (p.data.size - 1) b' a w' ∧ (w'.nBits.toNat : Int) ≤ w.nBits.toNat + d.actualTableLog.toNat := by
  have t := g.step hr hk hp o (by omega) (by omega) (by omega)
  rwa [show (p.len - 1).toInt.toNat = p.data.size - 1 by omega] at t
theorem goes2 (e : (p.len - 2).toInt = p.data.size - 2) (g : heldN d src (p.data.size - 1) a b w) : goes d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 2).toInt.toNat]! : Int64).toInt.toNat]! b :=
  g.goes hr hk hp (by omega) (by omega) (by omega)
theorem step2 (e : (p.len - 2).toInt = p.data.size - 2) (g : heldN d src (p.data.size - 1) a b w) (o : gone d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 2).toInt.toNat]! : Int64).toInt.toNat]! b b' w w') :
    heldN d src (p.data.size - 2) b' a w' ∧ (w'.nBits.toNat : Int) ≤ w.nBits.toNat + d.actualTableLog.toNat := by
  have t := g.step hr hk hp o (by omega) (by omega) (by omega)
  rwa [show (p.len - 2).toInt.toNat = p.data.size - 2 by omega] at t
theorem goes3 (e : (p.len - 3).toInt = p.data.size - 3) (g : heldN d src (p.data.size - 2) a b w) : goes d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 3).toInt.toNat]! : Int64).toInt.toNat]! b :=
  g.goes hr hk hp (by omega) (by omega) (by omega)
theorem step3 (e : (p.len - 3).toInt = p.data.size - 3) (g : heldN d src (p.data.size - 2) a b w) (o : gone d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 3).toInt.toNat]! : Int64).toInt.toNat]! b b' w w') :
    heldN d src (p.data.size - 3) b' a w' ∧ (w'.nBits.toNat : Int) ≤ w.nBits.toNat + d.actualTableLog.toNat := by
  have t := g.step hr hk hp o (by omega) (by omega) (by omega)
  rwa [show (p.len - 3).toInt.toNat = p.data.size - 3 by omega] at t
theorem goes4 (e : (p.len - 4).toInt = p.data.size - 4) (g : heldN d src (p.data.size - 3) a b w) : goes d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 4).toInt.toNat]! : Int64).toInt.toNat]! b :=
  g.goes hr hk hp (by omega) (by omega) (by omega)
theorem step4 (e : (p.len - 4).toInt = p.data.size - 4) (g : heldN d src (p.data.size - 3) a b w) (o : gone d.ct.stateTable d.ct.symbolTT.data[(conv p.data[(p.len - 4).toInt.toNat]! : Int64).toInt.toNat]! b b' w w') :
    heldN d src (p.data.size - 4) b' a w' ∧ (w'.nBits.toNat : Int) ≤ w.nBits.toNat + d.actualTableLog.toNat := by
  have t := g.step hr hk hp o (by omega) (by omega) (by omega)
  rwa [show (p.len - 4).toInt.toNat = p.data.size - 4 by omega] at t
end
theorem and_small {a c : Nat} (h : c < 4) : a &&& c = a % 4 &&& c := by
  have k : ∀ c : Fin 4, 3 &&& c.val = c.val := by decide
  rw [← Nat.and_two_pow_sub_one_eq_mod a 2, Nat.and_assoc, show 2 ^ 2 - 1 = 3 from rfl, k ⟨c, h⟩]
theorem nat_of {i : Int64} (h0 : 0 ≤ i.toInt) : i.toBitVec.toNat = i.toInt.toNat := by
  have := i.toInt_toBitVec; have q := BitVec.toInt_eq_toNat_cond i.toBitVec; split at q <;> omega
theorem and_one {i : Int64} (h0 : 0 ≤ i.toInt) : i &&& 1 = 1 ↔ i.toInt.toNat % 2 = 1 := by
  rw [← Int64.toBitVec_inj, ← BitVec.toNat_inj, Int64.toBitVec_and, BitVec.toNat_and, nat_of h0, show (1 : Int64).toBitVec.toNat = 1 from rfl, Nat.and_one_is_mod]
theorem and_two {i : Int64} (h0 : 0 ≤ i.toInt) : i &&& 2 = 0 ↔ i.toInt.toNat % 4 < 2 := by
  have k : ∀ c : Fin 4, c.val &&& 2 = 0 ↔ c.val < 2 := by decide
  rw [← Int64.toBitVec_inj, ← BitVec.toNat_inj, Int64.toBitVec_and, BitVec.toNat_and, nat_of h0, show (2 : Int64).toBitVec.toNat = 2 from rfl, show (0 : Int64).toBitVec.toNat = 0 from rfl, and_small (by decide)]
  exact k ⟨_, Nat.mod_lt _ (by decide)⟩
theorem tmod4 {n : Nat} : (n : Int).tmod 4 = 0 ↔ n % 4 = 0 := by
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]; omega
end fencgo
