import treego.lemmasv
/-! What the loops of `setMaxHeight` need that pay what is owed. -/
open Go2Lean Bridge Zstd.Written
namespace treego
variable {d e v : Scratch} {k i n' pos cost : Int64} {n m : UInt32} {a : Slice UInt64} {r r1 r2 : Slice UInt32} {b b' c nb x : UInt8} {w : UInt64} {y : UInt32}
theorem paying_start (h : uneven d k) (g : isBits (d.nodes.data[k.toInt.toNat]!) b) (l : ¬ b ≤ d.actualTableLog) (C : cutting d e k n cost)
    (t : ¬ d.actualTableLog < (conv (e.nodes.data[(conv n : Int64).toInt.toNat]! >>> 56) : UInt8)) (K : kept d e) (S : skipping e k m) (F : finding e r k c pos) (hp : ¬ 0 ≤ pos) :
    paying e r k m (if (b - d.actualTableLog).toNat < 64 then cost >>> Int64.ofNat (b - d.actualTableLog).toNat else if cost < 0 then -1 else 0) := by
  have N := h.nums; have gb : b.toNat = bs d.nodes k.toInt.toNat := g; have L := longer l
  obtain ⟨-, M, q, q0, q1, q2, q3⟩ := cut_done h g l C t
  rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at hp
  refine ⟨F.1, ?_⟩
  rw [half_pow cost q _ (by rw [sub8_nat (by omega)]; exact q0) (by rw [sub8_nat (by omega)]; omega), K.log]
  unfold skipping at S; rw [K.log] at S
  have G := F.2.2; rw [K.log] at G
  exact Paying.start (h.filled g) M N.2.1 S G (by omega) q1 q2 q3
theorem paying.size (P : paying e r k n cost) : r.data.size = 13 := P.1
theorem paying.small (P : paying e r k n cost) : cost.toInt ≤ k.toInt.toNat ∧ -cost.toInt ≤ k.toInt.toNat := by
  have O := P.2.1.many
  have : full e.actualTableLog.toNat (bs e.nodes) (k.toInt.toNat + 1) ≤ (k.toInt.toNat + 1) * 1 := upto_le fun j _ => by split <;> omega
  omega
theorem pos_cost (h : 0 < cost) : 0 < cost.toInt := by rw [Int64.lt_iff_toInt_lt] at h; exact h
theorem neg_cost (h : cost < 0) : cost.toInt < 0 := by rw [Int64.lt_iff_toInt_lt] at h; exact h
/-! ### The search for a rank, `nearest` -/
theorem one_lt (h : 1 < nb) : 1 < nb.toNat := by rw [UInt8.lt_iff_toNat_lt] at h; exact h
theorem pred8 (h : 1 < nb) : (nb - 1).toNat = nb.toNat - 1 := sub8_nat (Nat.le_of_lt (one_lt h))
theorem picked_low (h : ¬ 1 < nb) (a1 : 1 ≤ (nb.toNat : Int)) (a2 : (nb.toNat : Int) ≤ b.toNat) : picked r b nb := by
  rw [UInt8.lt_iff_toNat_lt, show (1 : UInt8).toNat = 1 from rfl] at h; exact ⟨by omega, by omega, .inr (by omega)⟩
theorem picked_here (h : ¬ r.data[(conv nb : Int64).toInt.toNat]! = 4042322160) (a1 : 1 ≤ (nb.toNat : Int)) (a2 : (nb.toNat : Int) ≤ b.toNat) : picked r b nb := by
  rw [at_u8, hist_none] at h; exact ⟨by omega, by omega, .inl h⟩
theorem ranked.high (z : ranked a r) (a2 : (nb.toNat : Int) ≤ b.toNat) (a3 : (b.toNat : Int) ≤ 12) : (conv nb : Int64).toInt < r.data.size := by rw [conv8_i, z.1]; omega
theorem ranked.high1 (z : ranked a r) (h : 1 < nb) (a2 : (nb.toNat : Int) ≤ b.toNat) (a3 : (b.toNat : Int) ≤ 12) : (conv (nb - 1) : Int64).toInt < r.data.size := by rw [conv8_i, z.1, pred8 h]; omega
theorem ranked.node (z : ranked a r) (h : ¬ r.data[(conv nb : Int64).toInt.toNat]! = 4042322160) (a1 : 1 ≤ (nb.toNat : Int)) (a2 : (nb.toNat : Int) ≤ b.toNat) (a3 : (b.toNat : Int) ≤ 12) :
    (conv (r.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt < a.data.size := by
  rw [at_u8] at h ⊢; rw [hist_none] at h; rw [conv32_i, z.2.1]
  have := (z.2.2 nb.toNat (by omega) (by omega)).resolve_left h
  show ((hist r nb.toNat : Nat) : Int) < _; omega
theorem ranked.node1 (z : ranked a r) (h : ¬ r.data[(conv (nb - 1) : Int64).toInt.toNat]! = 4042322160) (g : 1 < nb) (a2 : (nb.toNat : Int) ≤ b.toNat) (a3 : (b.toNat : Int) ≤ 12) :
    (conv (r.data[(conv (nb - 1) : Int64).toInt.toNat]!) : Int64).toInt < a.data.size := by
  have := pred8 g; have := one_lt g
  exact z.node h (b := b) (by omega) (by omega) a3
theorem near_less (g : 1 < nb) : ((nb - 1).toNat : Int).toNat < (nb.toNat : Int).toNat := by have := pred8 g; have := one_lt g; omega
theorem near_low (g : 1 < nb) : 1 ≤ ((nb - 1).toNat : Int) := by have := pred8 g; have := one_lt g; omega
theorem near_high (g : 1 < nb) (a2 : (nb.toNat : Int) ≤ b.toNat) : ((nb - 1).toNat : Int) ≤ b.toNat := by have := pred8 g; have := one_lt g; omega
/-! ### Which rank pays -/
theorem cost_nat (h : uneven d k) (P : paying e r k n cost) (c0 : 0 < cost) : (conv cost : UInt32).toNat = cost.toInt.toNat ∧ 1 ≤ cost.toInt.toNat ∧ cost.toInt.toNat < 256 := by
  have := pos_cost c0; have := P.small; have := h.nums
  exact ⟨convi_32 (by omega) (by omega), by omega, by omega⟩
theorem cost_some (h : uneven d k) (P : paying e r k n cost) (c0 : 0 < cost) : ¬ ((conv cost : UInt32).toNat : Int) = 0 := by have := cost_nat h P c0; omega
theorem first_rank (h : uneven d k) (P : paying e r k n cost) (c0 : 0 < cost) (g : isLog (conv cost) y) :
    1 ≤ ((conv y + 1 : UInt8).toNat : Int) ∧ ((conv y + 1 : UInt8).toNat : Int) ≤ 12 ∧ 2 ^ ((conv y + 1 : UInt8).toNat - 1) ≤ cost.toInt.toNat := by
  obtain ⟨a1, a2, a3⟩ := cost_nat h P c0
  have g : y.toNat = Nat.log2 _ := g
  rw [a1] at g
  have u : y.toNat < 8 := by rw [g]; exact (Nat.log2_lt (by omega)).2 (by omega)
  have e : (conv y + 1 : UInt8).toNat = y.toNat + 1 := by rw [UInt8.toNat_add, conv32_8]; show (_ % 256 + 1) % 256 = _; omega
  rw [e, Nat.add_sub_cancel, g]
  exact ⟨by omega, by omega, Nat.log2_self_le (by omega)⟩
theorem ranks (h : uneven d k) (P : paying e r k n cost) (j : Nat) (h1 : 1 ≤ j) (h2 : j < 13) : hist r j = none' ∨ j < e.actualTableLog.toNat ∧ hist r j ≤ k.toInt.toNat := by
  by_cases l : j < e.actualTableLog.toNat
  · rcases P.2.1.lasts j h1 l with g | g
    · exact .inl g.1
    · exact .inr ⟨l, g.1⟩
  · exact .inl (P.2.2.2 j (by omega) h2)
theorem ranked_of (h : uneven d k) (R : relined d e) (P : paying e r k n cost) : ranked e.nodes r := ⟨P.1, R.1, fun j a b => (ranks h P j a b).imp id fun g => by have := h.nums; omega⟩
theorem seeking_start (h : uneven d k) (P : paying e r k n cost) (c0 : 0 < cost) (g : isLog (conv cost) y) (p : picked r (conv y + 1) nb) : seeking r nb cost := by
  obtain ⟨a1, a2, a3⟩ := first_rank h P c0 g
  obtain ⟨p1, p2, p3⟩ := p
  refine ⟨p1, by omega, ?_⟩
  rcases p3 with p3 | p3
  · refine .inl ⟨p3, ?_⟩
    have := pos_cost c0
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show nb.toNat - 1 ≤ (conv y + 1 : UInt8).toNat - 1 by omega)
    have e : ((2 ^ (nb.toNat - 1) : Nat) : Int) = 2 ^ (nb.toNat - 1) := by simp
    omega
  · exact .inr fun j a b => by omega
theorem next8 (h : nb ≤ 11) : (nb + 1).toNat = nb.toNat + 1 := by rw [UInt8.le_iff_toNat_le, show (11 : UInt8).toNat = 11 from rfl] at h; rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
theorem seeking_less (h : nb ≤ 11) : (13 - ((nb + 1).toNat : Int)).toNat < (13 - (nb.toNat : Int)).toNat := by
  rw [next8 h]; rw [UInt8.le_iff_toNat_le, show (11 : UInt8).toNat = 11 from rfl] at h; omega
theorem seeking_next (S : seeking r nb cost) (h : nb ≤ 11) (g : decide (r.data[(conv nb : Int64).toInt.toNat]! = 4042322160) = true) : seeking r (nb + 1) cost := by
  have g := of_decide_eq_true g; rw [at_u8, hist_none] at g
  obtain ⟨s1, s2, s3⟩ := S
  unfold seeking; rw [next8 h]; rw [UInt8.le_iff_toNat_le, show (11 : UInt8).toNat = 11 from rfl] at h
  refine ⟨by omega, by omega, .inr fun j a b => ?_⟩
  by_cases c : j = nb.toNat
  · rw [c]; exact g
  · exact s3.resolve_left (fun t => t.1 g) j a (by omega)
theorem seeking.rank (S : seeking r nb cost) (z : r.data.size = 13) : (conv nb : Int64).toInt < r.data.size := by rw [conv8_i, z]; have := S.2.1; omega
theorem seeking.low (S : seeking r nb cost) (z : r.data.size = 13) : (conv (nb - 1) : Int64).toInt < r.data.size := by
  have := S.1; have := S.2.1; rw [conv8_i, z, sub8_nat (by show 1 ≤ _; omega)]; omega
/-- Rank `nb` pays. `r1` is `r`, with the node of rank `nb` for the next one too if that had none. -/
def Chosen (e : Scratch) (r r1 : Slice UInt32) (k : Int64) (n : UInt32) (nb : UInt8) (cost : Int64) : Prop :=
  paying e r k n cost ∧ 0 < cost.toInt ∧ k.toInt.toNat < 256 ∧ e.actualTableLog.toNat ≤ 11 ∧ e.nodes.data.size = 512 ∧ r1.data.size = 13 ∧ 1 ≤ nb.toNat ∧ nb.toNat < e.actualTableLog.toNat ∧
  hist r nb.toNat ≤ k.toInt.toNat ∧ ((2 ^ (nb.toNat - 1) : Int) ≤ cost.toInt ∨ ∀ j, 1 ≤ j → j < nb.toNat → hist r j = none') ∧
  ∀ j, hist r1 j = if j + 1 = nb.toNat ∧ hist r j = none' then hist r nb.toNat else hist r j
theorem chosen_same (P : paying e r k n cost) (h : uneven d k) (K : kept d e) (R : relined d e) (c0 : 0 < cost) (S : seeking r nb cost) (stop : ¬ (nb ≤ 11 ∧ r.data[(conv nb : Int64).toInt.toNat]! = 4042322160))
    (g : ¬ r.data[(conv (nb - 1) : Int64).toInt.toNat]! = 4042322160) : Chosen e r r k n nb cost := by
  have N := h.nums; have c0 := pos_cost c0
  obtain ⟨s1, s2, s3⟩ := S
  rw [at_u8, hist_none, UInt8.le_iff_toNat_le, show (11 : UInt8).toNat = 11 from rfl] at stop
  rw [at_u8, sub8_nat (by show 1 ≤ _; omega), hist_none] at g
  have kn : k.toInt.toNat < none' := Nat.lt_of_lt_of_le (show _ < 256 by omega) (by decide)
  obtain ⟨j, j1, j2, j3⟩ := P.2.1.short (by rw [K.log]; exact N.2.2.2.2.2.1) kn c0
  rw [K.log] at j2
  have rn : hist r nb.toNat ≠ none' := by
    rcases s3 with s3 | s3
    · exact s3.1
    · have : nb.toNat ≤ j := Classical.byContradiction fun g => j3 (s3 j j1 (by omega))
      exact fun g => stop ⟨by omega, g⟩
  have q := (ranks h P nb.toNat s1 (by omega)).resolve_left rn
  refine ⟨P, c0, by omega, by rw [K.log]; omega, R.1, P.1, s1, q.1, q.2, s3.imp (·.2) id, fun j => ?_⟩
  rw [ite_eq_right fun t => g ?_]
  rw [show nb.toNat - (1 : UInt8).toNat = j by show nb.toNat - 1 = j; omega]; exact t.2
theorem chosen_set (P : paying e r k n cost) (h : uneven d k) (K : kept d e) (R : relined d e) (c0 : 0 < cost) (S : seeking r nb cost) (stop : ¬ (nb ≤ 11 ∧ r.data[(conv nb : Int64).toInt.toNat]! = 4042322160))
    (g : r.data[(conv (nb - 1) : Int64).toInt.toNat]! = 4042322160) (hs : r1.data.size = r.data.size)
    (hk : ∀ q : Nat, r1.data[q]! = if q = (conv (nb - 1) : Int64).toInt.toNat then r.data[(conv nb : Int64).toInt.toNat]! else r.data[q]!) : Chosen e r r1 k n nb cost := by
  have N := h.nums; have c0 := pos_cost c0
  obtain ⟨s1, s2, s3⟩ := S
  rw [at_u8, hist_none, UInt8.le_iff_toNat_le, show (11 : UInt8).toNat = 11 from rfl] at stop
  have kn : k.toInt.toNat < none' := Nat.lt_of_lt_of_le (show _ < 256 by omega) (by decide)
  obtain ⟨j, j1, j2, j3⟩ := P.2.1.short (by rw [K.log]; exact N.2.2.2.2.2.1) kn c0
  rw [K.log] at j2
  have rn : hist r nb.toNat ≠ none' := by
    rcases s3 with s3 | s3
    · exact s3.1
    · have : nb.toNat ≤ j := Classical.byContradiction fun g => j3 (s3 j j1 (by omega))
      exact fun g => stop ⟨by omega, g⟩
  have q := (ranks h P nb.toNat s1 (by omega)).resolve_left rn
  have e1 : (conv (nb - 1) : Int64).toInt.toNat = nb.toNat - 1 := by rw [at_u8, sub8_nat (by show 1 ≤ _; omega)]; rfl
  rw [e1, hist_none] at g
  refine ⟨P, c0, by omega, by rw [K.log]; omega, R.1, hs.trans P.1, s1, q.1, q.2, s3.imp (·.2) id, fun j => ?_⟩
  rw [hist_set hk, e1, at_u8]
  by_cases t : j = nb.toNat - 1
  · subst t; rw [ite_eq_left rfl, ite_eq_left ⟨by omega, g⟩]
  · rw [ite_eq_right t, ite_eq_right fun t' => t (by omega)]
theorem Chosen.at (C : Chosen e r r1 k n nb cost) : hist r1 nb.toNat = hist r nb.toNat := by rw [C.2.2.2.2.2.2.2.2.2.2, ite_eq_right (by omega)]
theorem Chosen.rank (C : Chosen e r r1 k n nb cost) : (conv nb : Int64).toInt < r1.data.size := by
  obtain ⟨-, -, -, h1, -, h2, -, h3, -⟩ := C; rw [conv8_i, h2]; omega
theorem Chosen.rank2 (C : Chosen e r r1 k n nb cost) (hs : r2.data.size = r1.data.size) : (conv nb : Int64).toInt < r2.data.size := by rw [hs]; exact C.rank
theorem Chosen.node (C : Chosen e r r1 k n nb cost) : (conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt < e.nodes.data.size := by
  rw [conv32_i, at_u8]; have := C.at; obtain ⟨-, -, h1, -, h2, -, -, -, h3, -⟩ := C; rw [h2]; show ((hist r1 nb.toNat : Nat) : Int) < _; omega
theorem Chosen.low (C : Chosen e r r1 k n nb cost) (z : ¬ r1.data[(conv nb : Int64).toInt.toNat]! = 0) (sz : a.data.size = e.nodes.data.size)
    (hk : ∀ q : Nat, r2.data[q]! = if q = (conv nb : Int64).toInt.toNat then r1.data[(conv nb : Int64).toInt.toNat]! - 1 else r1.data[q]!) :
    (conv (r2.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt < a.data.size := by
  have z' : 0 < (r1.data[(conv nb : Int64).toInt.toNat]!).toNat := Nat.pos_of_ne_zero fun g => z (UInt32.toNat_inj.1 g)
  rw [hk, ite_eq_left rfl, conv32_i, prev32 z', sz]
  have := C.node; rw [conv32_i] at this; omega
theorem Chosen.left (C : Chosen e r r1 k n nb cost) : (cost - if (nb - 1).toNat < 64 then (1 : Int64) <<< Int64.ofNat (nb - 1).toNat else 0).toInt = cost.toInt - 2 ^ (nb.toNat - 1) := by
  have s := C.1.small
  obtain ⟨-, c0, h1, h2, -, -, h3, h4, -⟩ := C
  have e1 : (nb - 1).toNat = nb.toNat - 1 := sub8_nat (show 1 ≤ _ by omega)
  have p := pow_int (m := (nb - 1).toNat) (by omega)
  have q : 2 ^ (nb - 1).toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  have i1 := Int.ofNat_le.2 q; have i2 := Int.natCast_nonneg (2 ^ (nb - 1).toNat)
  rw [← p] at i1 i2
  rw [sub_ok (by omega), p, e1]; simp
theorem Chosen.less (C : Chosen e r r1 k n nb cost) : (cost - if (nb - 1).toNat < 64 then (1 : Int64) <<< Int64.ofNat (nb - 1).toNat else 0).toInt.toNat < cost.toInt.toNat := by
  rw [C.left]; have := C.2.1
  have : (1 : Int) ≤ 2 ^ (nb.toNat - 1) := by have := Int.ofNat_le.2 (Nat.one_le_two_pow (n := nb.toNat - 1)); simpa using this
  omega
theorem Chosen.pay (C : Chosen e r r1 k n nb cost) (g : isBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) x)
    (p : putBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) w (1 + x))
    (ha : ∀ q : Nat, a.data[q]! = if q = (conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat then w else e.nodes.data[q]!)
    (z : r2.data.size = r1.data.size) (o : ∀ j, j ≠ nb.toNat → hist r2 j = hist r1 j)
    (l : hist r2 nb.toNat = hist r nb.toNat - 1 ∧ 1 ≤ hist r nb.toNat ∧ bs e.nodes (hist r nb.toNat - 1) = e.actualTableLog.toNat - nb.toNat ∨
      hist r2 nb.toNat = none' ∧ (hist r nb.toNat = 0 ∨ bs e.nodes (hist r nb.toNat - 1) ≠ e.actualTableLog.toNat - nb.toNat)) :
    paying { e with nodes := a } r2 k n (cost - if (nb - 1).toNat < 64 then (1 : Int64) <<< Int64.ofNat (nb - 1).toNat else 0) := by
  have c := C.left; have A := C.at
  obtain ⟨⟨P1, O, P2, P3⟩, c0, h1, h2, -, h3, h4, h5, h6, h7, h8⟩ := C
  have B := bs_set p ha
  rw [idx32', at_u8] at B g
  have A' : (r1.data[nb.toNat]!).toNat = hist r nb.toNat := A
  rw [A'] at B g
  have g : x.toNat = bs e.nodes (hist r nb.toNat) := g
  have kn : k.toInt.toNat < none' := Nat.lt_of_lt_of_le h1 (by decide)
  have R := O.range _ h6
  have x1 : (1 + x).toNat = x.toNat + 1 := by rw [UInt8.toNat_add]; show (1 + _) % 256 = _; omega
  refine ⟨z.trans h3, ?_⟩
  show Paying _ _ _ (bs a) _ _
  rw [c]
  refine ⟨O.pay (p := hist r nb.toNat) kn c0 h4 h5 rfl (by omega) h7 (by rw [B, ite_eq_left rfl, x1, g]) (fun y hy => by rw [B, ite_eq_right hy]) (fun h => ?_) l (fun j a b => ?_), P2, fun j a b => ?_⟩
  · rw [o _ (by omega), h8]
    by_cases t : hist r (nb.toNat - 1) = none'
    · rw [ite_eq_left ⟨by omega, t⟩, ite_eq_left t]
    · rw [ite_eq_right (fun q => t q.2), ite_eq_right t]
  · rw [o j a, h8, ite_eq_right (by omega)]
  · have a : e.actualTableLog.toNat ≤ j := a
    rw [o j (by omega), h8, ite_eq_right (by omega)]; exact P3 j a b
/-- The first node: no other has its rank. -/
theorem Chosen.pay_first (C : Chosen e r r1 k n nb cost) (z0 : r1.data[(conv nb : Int64).toInt.toNat]! = 0) (g : isBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) x)
    (p : putBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) w (1 + x))
    (ha : ∀ q : Nat, a.data[q]! = if q = (conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat then w else e.nodes.data[q]!)
    (z : r2.data.size = r1.data.size) (hk : ∀ q : Nat, r2.data[q]! = if q = (conv nb : Int64).toInt.toNat then 4042322160 else r1.data[q]!) :
    paying { e with nodes := a } r2 k n (cost - if (nb - 1).toNat < 64 then (1 : Int64) <<< Int64.ofNat (nb - 1).toNat else 0) := by
  have A := C.at; rw [at_u8] at z0
  have A' : (r1.data[nb.toNat]!).toNat = hist r nb.toNat := A
  rw [z0] at A'
  refine C.pay g p ha z (fun j hj => ?_) (.inr ⟨?_, .inl A'.symm⟩) <;> rw [hist_set hk, at_u8]
  · rw [ite_eq_right hj]
  · rw [ite_eq_left rfl]; rfl
theorem Chosen.before (C : Chosen e r r1 k n nb cost) (z0 : ¬ r1.data[(conv nb : Int64).toInt.toNat]! = 0) (ha : ∀ q : Nat, a.data[q]! = if q = (conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat then w else e.nodes.data[q]!)
    (hk : ∀ q : Nat, r2.data[q]! = if q = (conv nb : Int64).toInt.toNat then r1.data[(conv nb : Int64).toInt.toNat]! - 1 else r1.data[q]!) (g' : isBits (a.data[(conv (r2.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) b) :
    1 ≤ hist r nb.toNat ∧ hist r2 nb.toNat = hist r nb.toNat - 1 ∧ b.toNat = bs e.nodes (hist r nb.toNat - 1) := by
  have A := C.at
  have A' : (r1.data[nb.toNat]!).toNat = hist r nb.toNat := A
  rw [at_u8] at z0 ha hk g'
  have z' : 0 < (r1.data[nb.toNat]!).toNat := Nat.pos_of_ne_zero fun g => z0 (UInt32.toNat_inj.1 g)
  have h2 : (r2.data[nb.toNat]!).toNat = hist r nb.toNat - 1 := by rw [hk, ite_eq_left rfl, prev32 z', A']
  rw [idx32', h2] at g'
  rw [idx32', A'] at ha
  refine ⟨by omega, h2, ?_⟩
  have g' : b.toNat = nBits _ := g'
  rw [ha, ite_eq_right (by omega)] at g'; exact g'
theorem Chosen.pay_on (C : Chosen e r r1 k n nb cost) (z0 : ¬ r1.data[(conv nb : Int64).toInt.toNat]! = 0) (g : isBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) x)
    (p : putBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) w (1 + x))
    (ha : ∀ q : Nat, a.data[q]! = if q = (conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat then w else e.nodes.data[q]!)
    (z : r2.data.size = r1.data.size) (hk : ∀ q : Nat, r2.data[q]! = if q = (conv nb : Int64).toInt.toNat then r1.data[(conv nb : Int64).toInt.toNat]! - 1 else r1.data[q]!)
    (g' : isBits (a.data[(conv (r2.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) b) (K : kept d e) (t : b = d.actualTableLog - nb) :
    paying { e with nodes := a } r2 k n (cost - if (nb - 1).toNat < 64 then (1 : Int64) <<< Int64.ofNat (nb - 1).toNat else 0) := by
  obtain ⟨b1, b2, b3⟩ := C.before z0 ha hk g'
  have lt : nb.toNat < e.actualTableLog.toNat := C.2.2.2.2.2.2.2.1
  rw [t, ← K.log, sub8_nat (by omega)] at b3
  exact C.pay g p ha z (fun j hj => by rw [hist_set hk, at_u8, ite_eq_right hj]) (.inl ⟨b2, b1, b3.symm⟩)
theorem Chosen.pay_last {r3 : Slice UInt32} (C : Chosen e r r1 k n nb cost) (z0 : ¬ r1.data[(conv nb : Int64).toInt.toNat]! = 0) (g : isBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) x)
    (p : putBits (e.nodes.data[(conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) w (1 + x))
    (ha : ∀ q : Nat, a.data[q]! = if q = (conv (r1.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat then w else e.nodes.data[q]!)
    (z : r2.data.size = r1.data.size) (hk : ∀ q : Nat, r2.data[q]! = if q = (conv nb : Int64).toInt.toNat then r1.data[(conv nb : Int64).toInt.toNat]! - 1 else r1.data[q]!)
    (g' : isBits (a.data[(conv (r2.data[(conv nb : Int64).toInt.toNat]!) : Int64).toInt.toNat]!) b) (K : kept d e) (t : ¬ b = d.actualTableLog - nb)
    (z3 : r3.data.size = r2.data.size) (hk3 : ∀ q : Nat, r3.data[q]! = if q = (conv nb : Int64).toInt.toNat then 4042322160 else r2.data[q]!) :
    paying { e with nodes := a } r3 k n (cost - if (nb - 1).toNat < 64 then (1 : Int64) <<< Int64.ofNat (nb - 1).toNat else 0) := by
  obtain ⟨b1, b2, b3⟩ := C.before z0 ha hk g'
  have lt : nb.toNat < e.actualTableLog.toNat := C.2.2.2.2.2.2.2.1
  refine C.pay g p ha (z3.trans z) (fun j hj => by rw [hist_set hk3, at_u8, ite_eq_right hj, hist_set hk, at_u8, ite_eq_right hj]) (.inr ⟨by rw [hist_set hk3, at_u8, ite_eq_left rfl]; rfl, .inr fun q => t ?_⟩)
  rw [← UInt8.toNat_inj, b3, q, ← K.log, sub8_nat (by omega)]
/-! ### The loop that takes back -/
theorem one_index : ((1 : Int64).toInt).toNat = 1 := rfl
theorem paying.first (P : paying e r k n cost) : (1 : Int64).toInt < r.data.size := by rw [P.1]; decide
theorem paying.skipping (P : paying e r k n cost) (c0 : cost < 0) (g : r.data[((1 : Int64).toInt).toNat]! = 4042322160) : skipping e k n := P.2.skipping (neg_cost c0) (hist_none.1 g)
theorem up_cost (c0 : cost < 0) : (cost + 1).toInt = cost.toInt + 1 := by have := neg_cost c0; have := cost.le_toInt; rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
theorem up_cost_le (c0 : cost < 0) : (cost + 1).toInt ≤ 0 := by rw [up_cost c0]; have := neg_cost c0; omega
theorem up_cost_less (c0 : cost < 0) : (-(cost + 1).toInt).toNat < (-cost.toInt).toNat := by rw [up_cost c0]; have := neg_cost c0; omega
theorem cost_le (h : ¬ 0 < cost) : cost.toInt ≤ 0 := by rw [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 from rfl] at h; omega
theorem pay_back {j : Nat} (h : uneven d k) (K : kept d e) (P : Paying e.actualTableLog.toNat k.toInt.toNat m.toNat (bs e.nodes) (hist r) cost.toInt) (z : r.data.size = 13) (c0 : cost < 0)
    (F : j ≤ k.toInt.toNat ∧ bs e.nodes j = e.actualTableLog.toNat ∧ ∀ x, x < j → bs e.nodes x < e.actualTableLog.toNat) (hy : y.toNat = j)
    (g : isBits (e.nodes.data[j]!) b) (p : putBits (e.nodes.data[j]!) w (b - 1)) (ha : ∀ q : Nat, a.data[q]! = if q = j then w else e.nodes.data[q]!)
    (hs : r1.data.size = r.data.size) (hk : ∀ q : Nat, r1.data[q]! = if q = 1 then y else r.data[q]!) : paying { e with nodes := a } r1 k m (cost + 1) := by
  have B := bs_set p ha; have N := h.nums
  have g : b.toNat = bs e.nodes j := g
  have kn : k.toInt.toNat < none' := Nat.lt_of_lt_of_le (show _ < 256 by omega) (by decide)
  have c := neg_cost c0
  obtain ⟨O, P2, P3⟩ := P
  obtain ⟨u, u1, u2⟩ := O.less c
  have u3 := O.range u u1
  refine ⟨hs.trans z, ?_⟩
  show Paying _ _ _ (bs a) _ _
  rw [up_cost c0]
  refine ⟨O.back (p := j) kn c F.1 F.2.1 F.2.2 (by rw [B, ite_eq_left rfl, sub8_nat (by show 1 ≤ _; omega), g, F.2.1]; rfl) (fun q hq => by rw [B, ite_eq_right hq]) (by rw [hist_set hk, ite_eq_left rfl, hy]) (fun q hq => by rw [hist_set hk, ite_eq_right hq]), P2, fun q q1 q2 => ?_⟩
  have q1 : e.actualTableLog.toNat ≤ q := q1
  rw [hist_set hk, ite_eq_right (by omega)]; exact P3 q q1 q2
theorem new_first (h : uneven d k) (K : kept d e) (P : paying e r k n cost) (c0 : cost < 0) (S : skipping e k m) (t : ¬ (conv (e.nodes.data[(conv m : Int64).toInt.toNat]! >>> 56) : UInt8) = d.actualTableLog) :
    m.toNat + 1 ≤ k.toInt.toNat ∧ bs e.nodes (m.toNat + 1) = e.actualTableLog.toNat ∧ ∀ x, x < m.toNat + 1 → bs e.nodes x < e.actualTableLog.toNat := by
  have N := h.nums
  rw [← UInt8.toNat_inj, get_bits, idx32', ← K.log] at t
  have R := (P.2.1.range _ S.1).2
  exact P.2.1.first (m := m.toNat) (Nat.lt_of_lt_of_le (show _ < 256 by omega) (by decide)) (neg_cost c0) (.inr ⟨rfl, S.1, Nat.lt_of_le_of_ne R t, S.2.1⟩)
theorem old_first (h : uneven d k) (P : paying e r k n cost) (c0 : cost < 0) (t : ¬ r.data[((1 : Int64).toInt).toNat]! = 4042322160) :
    hist r 1 + 1 ≤ k.toInt.toNat ∧ bs e.nodes (hist r 1 + 1) = e.actualTableLog.toNat ∧ ∀ x, x < hist r 1 + 1 → bs e.nodes x < e.actualTableLog.toNat := by
  have N := h.nums
  exact P.2.1.first (m := 0) (Nat.lt_of_lt_of_le (show _ < 256 by omega) (by decide)) (neg_cost c0) (.inl ⟨fun q => t (hist_none.2 q), rfl⟩)
theorem up32 {x : UInt32} (h : x.toNat < 512) : (x + 1).toNat = x.toNat + 1 := next32 (by omega)
theorem at_new (h : uneven d k) (R : relined d e) (S : skipping e k m) : (conv (m + 1) : Int64).toInt < e.nodes.data.size := by
  have := S.1; have := h.nums; rw [conv32_i, up32 (by omega), R.1]; omega
theorem at_old (h : uneven d k) (R : relined d e) (P : paying e r k n cost) (c0 : cost < 0) (t : ¬ r.data[((1 : Int64).toInt).toNat]! = 4042322160) : (conv (r.data[((1 : Int64).toInt).toNat]! + 1) : Int64).toInt < e.nodes.data.size := by
  have F := (old_first h P c0 t).1; have := h.nums
  have F : (r.data[1]!).toNat + 1 ≤ _ := F
  rw [one_index, conv32_i, up32 (by omega), R.1]; omega
theorem back_new (h : uneven d k) (K : kept d e) (P : paying e r k n cost) (c0 : cost < 0) (S : skipping e k m) (t : ¬ (conv (e.nodes.data[(conv m : Int64).toInt.toNat]! >>> 56) : UInt8) = d.actualTableLog)
    (g : isBits (e.nodes.data[(conv (m + 1) : Int64).toInt.toNat]!) b) (p : putBits (e.nodes.data[(conv (m + 1) : Int64).toInt.toNat]!) w (b - 1))
    (ha : ∀ q : Nat, a.data[q]! = if q = (conv (m + 1) : Int64).toInt.toNat then w else e.nodes.data[q]!) (hs : r1.data.size = r.data.size) (hk : ∀ q : Nat, r1.data[q]! = if q = ((1 : Int64).toInt).toNat then m + 1 else r.data[q]!) :
    paying { e with nodes := a } r1 k m (cost + 1) := by
  have F := new_first h K P c0 S t; have := h.nums
  have u := up32 (x := m) (by omega)
  rw [idx32', u] at g p ha
  exact pay_back h K (P.2.moved S) P.1 c0 F u g p ha hs hk
theorem back_old (h : uneven d k) (K : kept d e) (P : paying e r k n cost) (c0 : cost < 0) (t : ¬ r.data[((1 : Int64).toInt).toNat]! = 4042322160)
    (g : isBits (e.nodes.data[(conv (r.data[((1 : Int64).toInt).toNat]! + 1) : Int64).toInt.toNat]!) b) (p : putBits (e.nodes.data[(conv (r.data[((1 : Int64).toInt).toNat]! + 1) : Int64).toInt.toNat]!) w (b - 1))
    (ha : ∀ q : Nat, a.data[q]! = if q = (conv (r.data[((1 : Int64).toInt).toNat]! + 1) : Int64).toInt.toNat then w else e.nodes.data[q]!) (hs : r1.data.size = r.data.size)
    (hk : ∀ q : Nat, r1.data[q]! = if q = ((1 : Int64).toInt).toNat then r.data[((1 : Int64).toInt).toNat]! + 1 else r.data[q]!) : paying { e with nodes := a } r1 k n (cost + 1) := by
  have F := old_first h P c0 t; have := h.nums
  have F1 : (r.data[1]!).toNat + 1 ≤ _ := F.1
  have u : (r.data[1]! + 1).toNat = hist r 1 + 1 := up32 (x := r.data[1]!) (by omega)
  rw [one_index] at g p ha hk; rw [idx32', u] at g p ha
  exact pay_back h K P.2 P.1 c0 F u g p ha hs hk
theorem levelled_of (K : kept d e) (R : relined d e) (P : paying e r k n cost) (c1 : ¬ cost < 0) (c2 : cost.toInt ≤ 0) : levelled d e k d.actualTableLog := by
  rw [Int64.lt_iff_toInt_lt] at c1
  have z : (0 : Int64).toInt = 0 := rfl
  have Q := P.2; rw [show cost.toInt = 0 by omega, K.log] at Q
  exact ⟨R, Nat.le_refl _, Q.done⟩
theorem stop_of (h : ¬ decide (y = 4042322160) = true) : ¬ (nb ≤ 11 ∧ y = 4042322160) := fun q => h (decide_eq_true q.2)
theorem stop_at (h : ¬ nb ≤ 11) : ¬ (nb ≤ 11 ∧ y = 4042322160) := fun q => h q.1
theorem blank_len {hs} : (Slice.ofList (List.replicate 13 (0 : UInt32)) hs).len.toInt = 13 := by rw [len_int]; rfl
theorem blank_in {hs} (t : blank r i) (h : i < (Slice.ofList (List.replicate 13 (0 : UInt32)) hs).len) : i.toInt < r.data.size := by
  rw [Int64.lt_iff_toInt_lt, blank_len] at h; rw [t.1]; omega
theorem finding.byte' (F : finding e r k c pos) (K : kept d e) (l : ¬ c ≤ b) : b.toNat ≤ d.actualTableLog.toNat := by
  have := F.byte; rw [K.log] at this; rw [UInt8.le_iff_toNat_le] at l; omega
theorem blank_len0 {hs} : (0 : Int64).toInt ≤ (Slice.ofList (List.replicate 13 (0 : UInt32)) hs).len.toInt := by rw [blank_len]; decide
theorem blank_size {hs} : ((Slice.ofList (List.replicate 13 (0 : UInt32)) hs).data.size : Int) = (Slice.ofList (List.replicate 13 (0 : UInt32)) hs).len.toInt := (len_int _).symm
theorem pos_int (h : 0 ≤ pos) : 0 ≤ pos.toInt := Int64.le_iff_toInt_le.1 h
theorem rank_at (g : isBits w nb) (g' : isBits w b) (l : ¬ c ≤ b) (h : uneven d k) (K : kept d e) (F : finding e r k c pos) : (conv (d.actualTableLog - nb) : Int64).toInt < r.data.size := by
  have := F.byte' K l; have e : nb.toNat = b.toNat := Eq.trans g (Eq.symm g')
  exact rank_high h F.1 (by omega)
end treego
