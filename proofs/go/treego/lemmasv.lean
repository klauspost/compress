import treego.lemmass
import Bridge.HeightLoops
/-! What `setMaxHeight` needs: the steps of `Bridge/HeightLoops.lean` in Go's numbers. -/
open Go2Lean Bridge Zstd.Written
namespace treego
variable {d e v : Scratch} {k i n' pos cost : Int64} {n m : UInt32} {a : Slice UInt64} {r r1 r2 : Slice UInt32} {b b' c L nb : UInt8} {w : UInt64}
/-! ### Numbers -/
theorem pow_int {m : Nat} (h : m < 60) : (if m < 64 then (1 : Int64) <<< Int64.ofNat m else 0).toInt = ((2 ^ m : Nat) : Int) := by
  rw [ite_eq_left (by omega)]
  have : ∀ m : Fin 60, ((1 : Int64) <<< Int64.ofNat m.val).toInt = ((2 ^ m.val : Nat) : Int) := by decide +kernel
  exact this ⟨m, h⟩
theorem sub8_nat {x y : UInt8} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 h)
theorem none_iff (x : UInt32) : x = 4042322160 ↔ x.toNat = none' := ⟨fun h => by rw [h]; rfl, fun h => UInt32.toNat_inj.1 h⟩
theorem hist_none {j : Nat} : r.data[j]! = 4042322160 ↔ hist r j = none' := none_iff _
theorem idx8 (x : UInt8) : (conv x : Int64).toInt.toNat = x.toNat := by rw [conv8_i]; rfl
theorem idx32' (x : UInt32) : (conv x : Int64).toInt.toNat = x.toNat := by rw [conv32_i]; rfl
theorem at_pos8 (y : UInt8) : 0 ≤ (conv y : Int64).toInt := by rw [conv8_i]; exact Int.natCast_nonneg _
theorem half_pow (x : Int64) (q B : Nat) (h : x.toInt = q * 2 ^ B) (hB : B < 64) : (if B < 64 then x >>> Int64.ofNat B else if x < 0 then -1 else 0).toInt = q := by
  rw [ite_eq_left hB, ← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.sshiftRight', BitVec.toInt_sshiftRight]
  have : ((Int64.ofNat B).toBitVec.smod 64).toNat = B := by
    have : ∀ m : Fin 64, ((Int64.ofNat m.val).toBitVec.smod 64).toNat = m.val := by decide +kernel
    exact this ⟨B, hB⟩
  rw [this, Int64.toInt_toBitVec, h, Int.shiftRight_eq_div_pow]
  have e : ((2 ^ B : Nat) : Int) = 2 ^ B := by simp
  rw [← e]; exact Int.mul_ediv_cancel _ (by have := Nat.two_pow_pos B; omega)
/-! ### The state -/
theorem pred_low (h : 0 ≤ pos.toInt) : (pos - 1).toInt = pos.toInt - 1 := by have := pos.toInt_lt; rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
theorem uneven.nums (h : uneven d k) : d.nodes.data.size = 512 ∧ 1 ≤ d.actualTableLog.toNat ∧ d.actualTableLog.toNat ≤ 11 ∧ 0 ≤ k.toInt ∧ k.toInt < 256 ∧ k.toInt.toNat + 1 ≤ 2 ^ d.actualTableLog.toNat ∧ bs d.nodes k.toInt.toNat ≤ 37 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
theorem uneven.filled (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) : Filled k.toInt.toNat b.toNat (bs d.nodes) := by
  have g : b.toNat = bs d.nodes k.toInt.toNat := g
  rw [g]; exact h.2.2.2.2.2.2.2
theorem uneven.last (h : uneven d k) : k.toInt < d.nodes.data.size := by have := h.nums; omega
theorem relined.refl (h : uneven d k) : relined d d := ⟨h.1, fun _ => ⟨rfl, rfl⟩⟩
theorem relined.set {x : UInt8} {j : Nat} (h : relined d e) (g : putBits (e.nodes.data[j]!) w x) (sz : a.data.size = e.nodes.data.size) (ha : ∀ q : Nat, a.data[q]! = if q = j then w else e.nodes.data[q]!) :
    relined d { e with nodes := a } := by
  refine ⟨sz.trans h.1, fun q => ?_⟩
  have := h.2 q
  show nCount (a.data[q]!) = _ ∧ nSym (a.data[q]!) = _
  rw [ha]; by_cases c : q = j
  · subst c; rw [ite_eq_left rfl, g.1, g.2.2.1]; exact this
  · rw [ite_eq_right c]; exact this
theorem bs_set {x : UInt8} {j : Nat} (g : putBits (e.nodes.data[j]!) w x) (ha : ∀ q : Nat, a.data[q]! = if q = j then w else e.nodes.data[q]!) (q : Nat) : bs a q = if q = j then x.toNat else bs e.nodes q := by
  show nBits _ = _; rw [ha]; by_cases c : q = j
  · rw [ite_eq_left c, ite_eq_left c]; exact g.2.2.2
  · rw [ite_eq_right c, ite_eq_right c]
theorem levelled_short (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : b ≤ d.actualTableLog) : levelled d d k b :=
  ⟨relined.refl h, UInt8.le_iff_toNat_le.1 l, h.filled g⟩
theorem at_node {j : Nat} (h : uneven d k) (g : relined d e) (l : n.toNat ≤ k.toInt.toNat + j) (hj : j < 200) : (conv n : Int64).toInt < e.nodes.data.size := by
  rw [conv32_i, g.1]; have := h.nums; omega
/-! ### The loop that cuts -/
theorem longer (l : ¬ b ≤ L) : L.toNat < b.toNat := by rw [UInt8.le_iff_toNat_le] at l; omega
theorem cutting_start (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) : cutting d d k (conv k) 0 := by
  have N := h.nums
  show Cutting _ _ (conv k : UInt32).toNat _ _ 0
  rw [convi_32 (by omega) (by omega)]
  exact Cutting.start (h.filled g) (longer l) N.2.2.2.2.2.1
theorem cutting.lt (h : cutting d e k n cost) : n.toNat ≤ k.toInt.toNat := h.1
theorem cutting_next (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) (C : cutting d e k n cost) (g' : isBits (e.nodes.data[(conv n : Int64).toInt.toNat]!) b')
    (t : d.actualTableLog < (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8)) (p : putBits (e.nodes.data[(conv n : Int64).toInt.toNat]!) w d.actualTableLog)
    (ha : ∀ q : Nat, a.data[q]! = if q = (conv n : Int64).toInt.toNat then w else e.nodes.data[q]!) :
    1 ≤ n.toNat ∧ cutting d { e with nodes := a } k (n - 1) (cost + ((if (b - d.actualTableLog).toNat < 64 then 1 <<< Int64.ofNat (b - d.actualTableLog).toNat else 0) - if (b - b').toNat < 64 then 1 <<< Int64.ofNat (b - b').toNat else 0)) := by
  have N := h.nums; have F := h.filled g; have l := longer l
  have gb : b.toNat = bs d.nodes k.toInt.toNat := g
  rw [UInt8.lt_iff_toNat_lt, get_bits] at t; rw [idx32'] at t g' p ha
  have g' : b'.toNat = bs e.nodes n.toNat := g'
  have R := bs_set p ha
  have C : Cutting _ _ _ _ _ _ := C
  have le : b'.toNat ≤ b.toNat := by rw [g', C.at]; exact (F.range _ C.1).2
  obtain ⟨n1, S⟩ := C.next F t R
  refine ⟨n1, ?_⟩
  show Cutting _ _ (n - 1).toNat _ (bs a) _
  rw [prev32 (by omega)]
  have p1 := pow_int (m := (b - d.actualTableLog).toNat) (by rw [sub8_nat (by omega)]; omega)
  have p2 := pow_int (m := (b - b').toNat) (by rw [sub8_nat le]; omega)
  rw [sub8_nat (by omega)] at p1; rw [sub8_nat le] at p2
  have q1 : 2 ^ (b.toNat - d.actualTableLog.toNat) ≤ 2 ^ 37 := Nat.pow_le_pow_right (by decide) (by omega)
  have q2 : 2 ^ (b.toNat - b'.toNat) ≤ 2 ^ 37 := Nat.pow_le_pow_right (by decide) (by omega)
  have big : need (bs d.nodes k.toInt.toNat) (bs e.nodes) (k.toInt.toNat + 1) ≤ (k.toInt.toNat + 1) * 2 ^ 37 := upto_le fun x _ => Nat.pow_le_pow_right (by decide) (by omega)
  have q3 : 2 ^ bs d.nodes k.toInt.toNat ≤ 2 ^ 37 := Nat.pow_le_pow_right (by decide) (by omega)
  have e3 : ((2 ^ bs d.nodes k.toInt.toNat : Nat) : Int) = 2 ^ bs d.nodes k.toInt.toNat := by simp
  have e4 := Int.natCast_nonneg (2 ^ bs d.nodes k.toInt.toNat); rw [e3] at e4
  have z := C.2.2.2.1
  have big' : (k.toInt.toNat + 1) * 2 ^ 37 ≤ 256 * 2 ^ 37 := Nat.mul_le_mul_right _ (by omega)
  have i1 := Int.ofNat_le.2 q1; have i2 := Int.ofNat_le.2 q2; have j1 := Int.natCast_nonneg (2 ^ (b.toNat - d.actualTableLog.toNat)); have j2 := Int.natCast_nonneg (2 ^ (b.toNat - b'.toNat))
  rw [← p1] at i1 j1; rw [← p2] at i2 j2
  rw [sub8_nat (by omega), sub8_nat le, add_ok, sub_ok, p1, p2, g']
  · simpa using S
  all_goals (try rw [sub_ok]) <;> omega
theorem cut_done (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) (C : cutting d e k n cost)
    (t : ¬ d.actualTableLog < (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8)) :
    Skipping d.actualTableLog.toNat k.toInt.toNat n.toNat (bs e.nodes) ∧ (∀ x, x ≤ k.toInt.toNat → bs e.nodes x = min (bs d.nodes x) d.actualTableLog.toNat) ∧
    ∃ q : Nat, cost.toInt = q * 2 ^ (b.toNat - d.actualTableLog.toNat) ∧ 1 ≤ q ∧ q < full d.actualTableLog.toNat (bs e.nodes) (k.toInt.toNat + 1) ∧ need d.actualTableLog.toNat (bs e.nodes) (k.toInt.toNat + 1) = 2 ^ d.actualTableLog.toNat + q := by
  rw [UInt8.lt_iff_toNat_lt, get_bits, idx32'] at t
  exact Cutting.stop (h.filled g) (longer l) h.nums.2.2.2.2.2.1 C t
/-! ### The loops that skip -/
theorem kept.log (g : kept d e) : e.actualTableLog = d.actualTableLog := g.2.2.1
theorem skipping_start (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) (C : cutting d e k n cost)
    (t : ¬ d.actualTableLog < (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8)) (K : kept d e) : skipping e k n := by
  unfold skipping; rw [K.log]; exact (cut_done h g l C t).1
theorem skipping.lt (h : skipping e k n) : n.toNat ≤ k.toInt.toNat := h.1
theorem skipping_next (S : skipping e k n) (K : kept d e) (t : (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8) = d.actualTableLog) : 1 ≤ n.toNat ∧ skipping e k (n - 1) := by
  rw [← UInt8.toNat_inj, get_bits, idx32', ← K.log] at t
  have := Skipping.next S t
  exact ⟨this.1, by unfold skipping; rw [prev32 (by omega)]; exact this.2⟩
theorem less_one (h : 1 ≤ n.toNat) : ((n - 1).toNat : Int).toNat < (n.toNat : Int).toNat := by rw [prev32 (by omega)]; omega
/-! ### The last node of each length -/
theorem hist_set {j : Nat} {x : UInt32} (hk : ∀ q : Nat, r1.data[q]! = if q = j then x else r.data[q]!) (q : Nat) : hist r1 q = if q = j then x.toNat else hist r q := by
  show UInt32.toNat _ = _; rw [hk]; split <;> rfl
theorem blank_start {hs} : blank (Slice.ofList (List.replicate 13 0) hs) 0 := ⟨rfl, fun j hj => by have : (j : Int) < 0 := hj; omega⟩
theorem blank_next (t : blank r i) (h0 : 0 ≤ i.toInt) (hi : i < n') (hs : r1.data.size = r.data.size) (hk : ∀ q : Nat, r1.data[q]! = if q = i.toInt.toNat then 4042322160 else r.data[q]!) : blank r1 (i + 1) := by
  have u := encgo.up_int hi h0
  refine ⟨hs.trans t.1, fun j hj => ?_⟩
  rw [hist_set hk]; by_cases c : j = i.toInt.toNat
  · rw [ite_eq_left c]; rfl
  · rw [ite_eq_right c]; exact t.2 j (by omega)
theorem blank.size (t : blank r i) : r.data.size = 13 := t.1
theorem finding_start (S : skipping e k n) (t : blank r i) (hi : ¬ i < n') (hn : n'.toInt = 13) (h : uneven d k) (K : kept d e) : finding e r k d.actualTableLog (conv n) := by
  have N := h.nums; have l := S.lt
  rw [Int64.lt_iff_toInt_lt] at hi
  refine ⟨t.1, by rw [conv32_i]; omega, ?_⟩
  rw [conv32_i, K.log]
  unfold skipping at S; rw [K.log] at S
  exact Finding.start S (fun j hj => t.2 j (by omega)) N.2.2.1
theorem finding.size (F : finding e r k c pos) : r.data.size = 13 := F.1
theorem finding.lt (h : uneven d k) (R : relined d e) (F : finding e r k c pos) : pos.toInt < e.nodes.data.size := by
  have := F.2.2.1; have := h.nums; rw [R.1]; omega
theorem finding_less (h : 0 ≤ pos) : ((pos - 1).toInt + 1).toNat < (pos.toInt + 1).toNat := by
  rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at h
  rw [pred_low h]; omega
/-- The lengths, as they are when the loop that pays begins. -/
theorem cut_filled (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) (C : cutting d e k n cost)
    (t : ¬ d.actualTableLog < (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8)) (x y : Nat) (hx : x ≤ y) (hy : y ≤ k.toInt.toNat) :
    bs e.nodes x ≤ bs e.nodes y ∧ 1 ≤ bs e.nodes x := by
  have M := (cut_done h g l C t).2.1; have F := h.filled g; have N := h.nums
  rw [M x (by omega), M y hy]; have := F.order x y hx hy; have := F.range x (by omega); omega
theorem finding_skip (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) (C : cutting d e k n cost)
    (t : ¬ d.actualTableLog < (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8)) (h0 : 0 ≤ pos) (F : finding e r k c pos) (g' : isBits (e.nodes.data[pos.toInt.toNat]!) b') (le : c ≤ b') : finding e r k c (pos - 1) := by
  rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at h0; rw [UInt8.le_iff_toNat_le] at le
  have p := pred_low h0
  obtain ⟨f1, f2, f3⟩ := F
  have e1 : pos.toInt = (pos.toInt.toNat : Nat) := by omega
  refine ⟨f1, by omega, ?_⟩
  rw [e1] at f3; rw [p, e1]
  exact Finding.skip (fun x y a b => (cut_filled h g l C t x y a b).1) f3 (Nat.le_trans le (Nat.le_of_eq g'))
theorem finding.byte (F : finding e r k c pos) : c.toNat ≤ e.actualTableLog.toNat := F.2.2.2.1
theorem rank_high (h : uneven d k) (sz : r.data.size = 13) (le : b'.toNat ≤ d.actualTableLog.toNat) : (conv (d.actualTableLog - b') : Int64).toInt < r.data.size := by
  rw [conv8_i, sub8_nat le]; have := h.nums; omega
theorem finding_put (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) (C : cutting d e k n cost)
    (t : ¬ d.actualTableLog < (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8)) (K : kept d e) (h0 : 0 ≤ pos) (F : finding e r k c pos) (g' : isBits (e.nodes.data[pos.toInt.toNat]!) b') (g2 : isBits (e.nodes.data[pos.toInt.toNat]!) nb)
    (le : ¬ c ≤ b') (hs : r1.data.size = r.data.size) (hk : ∀ q : Nat, r1.data[q]! = if q = (conv (d.actualTableLog - nb) : Int64).toInt.toNat then (conv pos : UInt32) else r.data[q]!) : finding e r1 k nb (pos - 1) := by
  have g' : b'.toNat = bs e.nodes pos.toInt.toNat := g'; have g2 : nb.toNat = bs e.nodes pos.toInt.toNat := g2
  rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at h0; rw [UInt8.le_iff_toNat_le] at le
  have p := pred_low h0; have N := h.nums; have by' := F.byte; rw [K.log] at by'
  obtain ⟨f1, f2, f3⟩ := F
  have pk := f3.1
  have e1 : pos.toInt = (pos.toInt.toNat : Nat) := by omega
  refine ⟨hs.trans f1, by omega, ?_⟩
  rw [e1, K.log] at f3; rw [p, e1, g2, K.log]
  refine Finding.put f3 (by omega) (cut_filled h g l C t _ _ (Nat.le_refl _) (by omega)).2 fun j => ?_
  rw [hist_set hk, idx8, sub8_nat (by omega), convi_32 (by omega) (by omega), g2]
end treego
