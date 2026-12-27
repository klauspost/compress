import encgo.share
/-! zstd's `genCodes`: each number gets its code, and the histograms count the codes. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
variable {d e f : fseEncoder} {x : Slice UInt32} {i n : Int64} {v w a : UInt32}

/-! ### The codes -/
/-- `Names`, as a check. -/
def isNamed (p : Zstd.Seq.Part) (c v : Nat) : Bool := match Zstd.Dec.row p c with | some r => decide (r.1 ≤ v) && decide (v < r.1 + 2 ^ r.2) | none => false
theorem names_of {p : Zstd.Seq.Part} {c v : Nat} (h : isNamed p c v = true) : Names p c v := by
  unfold isNamed at h
  split at h
  · rename_i r e; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨r, e, h⟩
  · cases h
set_option maxRecDepth 20000 in
theorem ll_small : ∀ k : Fin 64, isNamed .ll (llCodeTable.data[k.val]!).toNat k.val = true ∧ (llCodeTable.data[k.val]!).toNat ≤ 35 := by decide +kernel
set_option maxRecDepth 20000 in
theorem ml_small : ∀ k : Fin 128, isNamed .ml (mlCodeTable.data[k.val]!).toNat (k.val + 3) = true ∧ (mlCodeTable.data[k.val]!).toNat ≤ 52 := by decide +kernel
theorem ll_row : ∀ k : Fin 11, Zstd.Dec.row .ll (k.val + 25) = some (2 ^ (k.val + 6), k.val + 6) := by decide +kernel
theorem ml_row : ∀ k : Fin 10, Zstd.Dec.row .ml (k.val + 43) = some (2 ^ (k.val + 7) + 3, k.val + 7) := by decide +kernel
theorem low6 (h : v ≤ 63) : (conv (v &&& 63) : Int64).toInt = v.toNat ∧ v.toNat < 64 := by
  have h : v.toNat ≤ 63 := UInt32.le_iff_toNat_le.1 h
  have e : (v &&& 63).toNat = v.toNat := by rw [UInt32.toNat_and]; show v.toNat &&& (2 ^ 6 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  refine ⟨?_, by omega⟩
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]; rw [Int64.toInt_ofInt_of_le, e] <;> rw [e] <;> omega
theorem low7 (h : v ≤ 127) : (conv (v &&& 127) : Int64).toInt = v.toNat ∧ v.toNat < 128 := by
  have h : v.toNat ≤ 127 := UInt32.le_iff_toNat_le.1 h
  have e : (v &&& 127).toNat = v.toNat := by rw [UInt32.toNat_and]; show v.toNat &&& (2 ^ 7 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  refine ⟨?_, by omega⟩
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]; rw [Int64.toInt_ofInt_of_le, e] <;> rw [e] <;> omega
theorem ll_table (h : v ≤ 63) : ((llCodeTable.data[(conv (v &&& 63) : Int64).toInt.toNat]!).toNat : Int) ≤ 35 ∧ namesLL (llCodeTable.data[(conv (v &&& 63) : Int64).toInt.toNat]!) v := by
  obtain ⟨a, b⟩ := low6 h
  have q := ll_small ⟨v.toNat, b⟩
  rw [a, Int.toNat_natCast]; exact ⟨by have := q.2; dsimp only at this; omega, names_of q.1⟩
theorem ml_table (h : v ≤ 127) : ((mlCodeTable.data[(conv (v &&& 127) : Int64).toInt.toNat]!).toNat : Int) ≤ 52 ∧ namesML (mlCodeTable.data[(conv (v &&& 127) : Int64).toInt.toNat]!) v := by
  obtain ⟨a, b⟩ := low7 h
  have q := ml_small ⟨v.toNat, b⟩
  rw [a, Int.toNat_natCast]; exact ⟨by have := q.2; dsimp only at this; omega, names_of q.1⟩
theorem ll_idx (h : v ≤ 63) : 0 ≤ (conv (v &&& 63) : Int64).toInt ∧ (conv (v &&& 63) : Int64).toInt < (llCodeTable.data.size : Int) := by
  obtain ⟨a, b⟩ := low6 h
  rw [a]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (Nat.lt_of_lt_of_eq b llCodeTable.size_eq.symm)⟩
theorem ml_idx (h : v ≤ 127) : 0 ≤ (conv (v &&& 127) : Int64).toInt ∧ (conv (v &&& 127) : Int64).toInt < (mlCodeTable.data.size : Int) := by
  obtain ⟨a, b⟩ := low7 h
  rw [a]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (Nat.lt_of_lt_of_eq b mlCodeTable.size_eq.symm)⟩
/-- What `highBit` finds. -/
def Spans (w v : UInt32) : Prop := 2 ^ w.toNat ≤ v.toNat ∧ v.toNat < 2 ^ (w.toNat + 1)
theorem spans_of (h : logOf v w) (z : ¬ v ≤ a) : Spans w v := by
  have n : v ≠ 0 := fun q => z (by rw [q]; exact UInt32.le_iff_toNat_le.2 (Nat.zero_le _))
  have e : w.toNat = Nat.log2 v.toNat := h.trans (ite_eq_right n)
  unfold Spans; rw [e]; exact (Nat.log2_eq_iff fun q => n (UInt32.toNat_inj.1 q)).1 rfl
theorem span_le {k m : Nat} (h : Spans w v) (l : 2 ^ k ≤ v.toNat) (u : v.toNat < 2 ^ m) : k ≤ w.toNat ∧ w.toNat < m :=
  ⟨Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt l h.2)), (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt h.1 u)⟩
theorem ll_large (h : logOf v w) (l : ¬ v ≤ 63) (u : (v.toNat : Int) < 131072) : (((conv w : UInt8) + 19).toNat : Int) ≤ 35 ∧ namesLL ((conv w : UInt8) + 19) v := by
  have h := spans_of h l
  have l : 63 < v.toNat := Nat.lt_of_not_le fun q => l (UInt32.le_iff_toNat_le.2 q)
  obtain ⟨a, b⟩ := span_le (k := 6) (m := 17) h (by omega) (by omega)
  have e : ((conv w : UInt8) + 19).toNat = w.toNat + 19 := by rw [UInt8.toNat_add, conv32_8]; show (_ + 19) % 256 = _; omega
  have r := ll_row ⟨w.toNat - 6, by omega⟩
  dsimp only at r; rw [show w.toNat - 6 + 25 = w.toNat + 19 by omega, show w.toNat - 6 + 6 = w.toNat by omega] at r
  exact ⟨by rw [e]; omega, _, by rw [e]; exact r, h.1, by have := h.2; rw [Nat.pow_succ] at this; dsimp only; omega⟩
theorem ml_large (h : logOf v w) (l : ¬ v ≤ 127) (u : (v.toNat : Int) < 131072) : (((conv w : UInt8) + 36).toNat : Int) ≤ 52 ∧ namesML ((conv w : UInt8) + 36) v := by
  have h := spans_of h l
  have l : 127 < v.toNat := Nat.lt_of_not_le fun q => l (UInt32.le_iff_toNat_le.2 q)
  obtain ⟨a, b⟩ := span_le (k := 7) (m := 17) h (by omega) (by omega)
  have e : ((conv w : UInt8) + 36).toNat = w.toNat + 36 := by rw [UInt8.toNat_add, conv32_8]; show (_ + 36) % 256 = _; omega
  have r := ml_row ⟨w.toNat - 7, by omega⟩
  dsimp only at r; rw [show w.toNat - 7 + 43 = w.toNat + 36 by omega, show w.toNat - 7 + 7 = w.toNat by omega] at r
  exact ⟨by rw [e]; omega, _, by rw [e]; exact r, Nat.add_le_add_right h.1 3, by have := h.2; rw [Nat.pow_succ] at this; dsimp only; omega⟩
theorem off_of {x : Int64} (h : x.toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32) (z : ¬ (v.toNat : Int) = 0) (u : (v.toNat : Int) < 2147483648) : ((conv x : UInt8).toNat : Int) ≤ 30 ∧ namesOF (conv x) v := by
  have l := (Nat.log2_lt (n := v.toNat) (k := 31) (by omega)).2 (by omega)
  have e : (conv x : UInt8).toNat = Nat.log2 v.toNat := by
    simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; rw [h.1]; simp; omega
  obtain ⟨a, b⟩ := (Nat.log2_eq_iff (n := v.toNat) (k := v.toNat.log2) (by omega)).1 rfl
  exact ⟨by omega, _, by rw [e]; exact ite_eq_left (by omega), a, by rw [Nat.pow_succ] at b; dsimp only; omega⟩
theorem llCode.correct : llCode.spec := by
  intro v
  vcgen [llCode]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible exact (ll_idx a!).1
    | with_reducible exact (ll_idx a!).2
    | with_reducible exact (ll_table a!).1
    | with_reducible exact (ll_table a!).2
    | with_reducible exact (ll_large a! a! a!).1
    | with_reducible exact (ll_large a! a! a!).2
    | skip
go_spec llCode.correct
theorem mlCode.correct : mlCode.spec := by
  intro v
  vcgen [mlCode]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible exact (ml_idx a!).1
    | with_reducible exact (ml_idx a!).2
    | with_reducible exact (ml_table a!).1
    | with_reducible exact (ml_table a!).2
    | with_reducible exact (ml_large a! a! a!).1
    | with_reducible exact (ml_large a! a! a!).2
    | skip
go_spec mlCode.correct
theorem ofCode.correct : ofCode.spec := by
  intro v
  vcgen [ofCode, Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible exact (byte_idx _).1
    | with_reducible exact (byte_idx _).2
    | with_reducible exact (off_of (bits_4 a! a!) a! a!).1
    | with_reducible exact (off_of (bits_4 a! a!) a! a!).2
    | with_reducible exact (off_of (bits_3 a! a!) a! a!).1
    | with_reducible exact (off_of (bits_3 a! a!) a! a!).2
    | with_reducible exact (off_of (bits_2 a! a!) a! a!).1
    | with_reducible exact (off_of (bits_2 a! a!) a! a!).2
    | with_reducible exact (off_of (bits_1 a! a!) a! a!).1
    | with_reducible exact (off_of (bits_1 a! a!) a! a!).2
go_spec ofCode.correct
theorem fseEncoder.HistogramFinished.correct : fseEncoder.HistogramFinished.spec := by
  intro s m c
  vcgen [fseEncoder.HistogramFinished]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | contradiction
    | (refine ⟨rfl, ?_⟩; show ((conv m : UInt16) + 1).toNat = _; have := m.toNat_lt; rw [UInt16.toNat_add, conv8_16]; show (_ + 1) % 65536 = _; omega)
    | skip
go_spec fseEncoder.HistogramFinished.correct

/-! ### The largest count, and the last -/
theorem max_nat (a b : UInt32) : (max a b).toNat = max a.toNat b.toNat := by
  show (if a ≤ b then b else a).toNat = _
  split <;> rename_i h <;> rw [UInt32.le_iff_toNat_le] at h <;> omega
theorem zero_nat (a : UInt32) : a = 0 ↔ a.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => UInt32.toNat_inj.1 h⟩
theorem seen_start {h : Slice UInt32} : seen h 0 0 0 := ⟨fun k hk => absurd hk (Nat.not_lt_zero k), .inl rfl⟩
theorem seen_next {h : Slice UInt32} {ms : Int64} {mc : UInt32} (S : seen h i ms mc) (hi : i < n) (h0 : 0 ≤ i.toInt) (z : ¬ h.data[i.toInt.toNat]! = 0) : seen h (i + 1) i (max mc h.data[i.toInt.toNat]!) := by
  have u : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by have := (up_int hi h0).1; omega
  have m := max_nat mc h.data[i.toInt.toNat]!
  unfold seen; rw [u, m]
  refine ⟨fun k hk => ⟨?_, fun g => absurd hk (by omega)⟩, .inr ⟨z, ?_⟩⟩
  · by_cases e : k = i.toInt.toNat
    · rw [e]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (S.1 k (by omega)).1 (Nat.le_max_left _ _)
  · by_cases l : mc.toNat ≤ (h.data[i.toInt.toNat]!).toNat
    · exact ⟨_, Nat.lt_succ_self _, UInt32.toNat_inj.1 (by rw [m]; omega)⟩
    · rcases S.2 with q | ⟨-, k, hk, q⟩
      · rw [zero_nat] at q; omega
      · exact ⟨k, by omega, UInt32.toNat_inj.1 (by rw [m, q]; omega)⟩
theorem seen_skip {h : Slice UInt32} {ms : Int64} {mc : UInt32} (S : seen h i ms mc) (hi : i < n) (h0 : 0 ≤ i.toInt) (z : h.data[i.toInt.toNat]! = 0) : seen h (i + 1) ms (max mc h.data[i.toInt.toNat]!) := by
  have u : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by have := (up_int hi h0).1; omega
  have m : max mc h.data[i.toInt.toNat]! = mc := UInt32.toNat_inj.1 (by rw [max_nat, (zero_nat _).1 z]; omega)
  unfold seen; rw [u, m]
  refine ⟨fun k hk => ?_, S.2.imp_right fun ⟨a, k, hk, q⟩ => ⟨a, k, by omega, q⟩⟩
  by_cases e : k = i.toInt.toNat
  · rw [e, z]; exact ⟨Nat.zero_le _, fun _ => rfl⟩
  · exact S.1 k (by omega)
theorem top_of {h : Slice UInt32} {ms : Int64} {mc : UInt32} (S : seen h i ms mc) (hi : ¬ i < h.len) (h1 : i.toInt ≤ Int64.toInt h.len) (h2 : (h.data.size : Int) = Int64.toInt h.len) (h3 : (h.data.size : Int) ≤ 256) (a : 0 ≤ ms.toInt) (b : ms.toInt < (h.data.size : Int)) :
    ((conv ms : UInt8).toNat : Int) < (h.data.size : Int) ∧ topmost h (conv ms) (conv mc) := by
  have c := convi_8 a (by omega)
  have e : i.toInt.toNat = h.data.size := by rw [Int64.lt_iff_toInt_lt] at hi; omega
  have m : (conv mc : Int64).toInt = mc.toNat := conv32_i mc
  have l := mc.toNat_lt
  unfold seen at S; rw [e] at S
  refine ⟨by omega, ?_⟩
  unfold topmost; rw [c, m, Int.toNat_natCast]
  refine ⟨by omega, by omega, S.1, S.2.imp (fun q => by rw [q]; rfl) fun ⟨q, k, hk, r⟩ => ⟨q, k, hk, by rw [r]⟩⟩
theorem histMax.correct : histMax.spec := by
  intro h
  vcgen [histMax]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals (try subst_vars)
  all_goals first
    | with_reducible exact seen_start
    | with_reducible exact (top_of a! a! a! a! a! a! a!).1
    | with_reducible exact (top_of a! a! a! a! a! a! a!).2
    | with_reducible exact seen_next a! a! a! a!
    | with_reducible exact seen_skip a! a! a! a!
    | with_reducible exact up_low a! a!
    | with_reducible exact up_high a! a!
    | with_reducible exact up_less a! a!
    | c_num
    | skip
go_spec histMax.correct
/-! ### The histograms -/
theorem names_lt {p : Zstd.Seq.Part} {c v : Nat} (h : Names p c v) : c < Zstd.Dec.codes p := by
  obtain ⟨r, e, -⟩ := h
  refine Nat.lt_of_not_le fun l => ?_
  have : Zstd.Dec.row p c = none := by
    cases p
    · change 36 ≤ c at l; unfold Zstd.Dec.row; dsimp only; rw [ite_eq_right (by omega)]; exact List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
    · change 53 ≤ c at l; unfold Zstd.Dec.row; dsimp only; rw [ite_eq_right (by omega)]; exact List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
    · change 31 ≤ c at l; exact ite_eq_right (by omega)
  rw [this] at e; cases e
theorem often_le (f : Nat → Nat) (c n : Nat) : often f c n ≤ n := by
  have := upto_le (n := n) (m := 1) (f := fun k => if f k = c then 1 else 0) fun k _ => by split <;> omega
  exact Nat.le_trans this (by omega)
theorem often_pos {f : Nat → Nat} {k n : Nat} (h : k < n) : 1 ≤ often f (f k) n := by
  have := upto_single (n := n) (k := k) (f := fun j => if f j = f k then 1 else 0) h
  rw [ite_eq_left rfl] at this; exact this
/-- Every value is one of the codes, so the counts add up to all of them. -/
theorem tally_all {f : Nat → Nat} {m n : Nat} (h : ∀ k, k < n → f k < m) : upto (fun c => often f c n) m = n := by
  induction n with
  | zero => exact upto_zero fun _ _ => rfl
  | succ n ih =>
    have a := upto_update (f := fun c => often f c (n + 1)) (g := fun c => if c = f n then often f c (n + 1) else often f c n) (h n (Nat.lt_succ_self n)) fun j hj => by
      rw [ite_eq_right hj]; show often f j n + (if f n = j then 1 else 0) = _; rw [ite_eq_right (Ne.symm hj)]; rfl
    have b := upto_update (f := fun c => if c = f n then often f c (n + 1) else often f c n) (g := fun c => often f c n) (h n (Nat.lt_succ_self n)) fun j hj => ite_eq_right hj
    rw [ite_eq_left rfl] at a b
    have c : often f (f n) (n + 1) = often f (f n) n + 1 := by show _ + (if f n = f n then 1 else 0) = _; rw [ite_eq_left rfl]; rfl
    have := ih fun k hk => h k (by omega)
    omega
theorem Tallied.start {f : Nat → Nat} {codes : Nat} {cnt : Slice UInt32} (z : cnt.data.size = 256) (h : ∀ c, c < codes → cnt.data[c]! = 0) : Tallied f codes 0 cnt :=
  ⟨z, fun c hc => by rw [h c hc]; rfl⟩
theorem Tallied.next {f g : Nat → Nat} {codes n : Nat} {cnt c' : Slice UInt32} {x : UInt8} (T : Tallied f codes n cnt) (same : ∀ k, k < n → g k = f k) (gx : g n = x.toNat) (hn : n < 65535)
    (sz : c'.data.size = cnt.data.size) (s : ∀ k : Nat, c'.data[k]! = if k = (conv x : Int64).toInt.toNat then cnt.data[(conv x : Int64).toInt.toNat]! + 1 else cnt.data[k]!) : Tallied g codes (n + 1) c' := by
  refine ⟨sz.trans T.1, fun c hc => ?_⟩
  have o : often g c n = often f c n := upto_congr fun k hk => by rw [same k hk]
  have u : often g c (n + 1) = often f c n + if g n = c then 1 else 0 := congrArg (· + if g n = c then 1 else 0) o
  have t := T.2 c hc
  have l := often_le f c n
  rw [s, conv8_i, Int.toNat_natCast, u, gx]
  by_cases e : c = x.toNat
  · rw [ite_eq_left e, ← e, ite_eq_left rfl, UInt32.toNat_add, t]; show (_ + 1) % 4294967296 = _; omega
  · rw [ite_eq_right e, ite_eq_right fun q => e q.symm]; exact t
/-- What `histMax` finds in a copy of the first counts. -/
theorem ends_of {f : Nat → Nat} {codes n : Nat} {cnt x : Slice UInt32} {len l : UInt16} {ms : UInt8} {mc : Int64} (T : Tallied f codes n cnt) (h1 : 1 ≤ n) (lt : f 0 < codes) (l1 : l.toNat = codes)
    (H : tells cnt l x) (b : (ms.toNat : Int) < (x.data.size : Int)) (S : topmost x ms mc) (e : len.toNat = ms.toNat + 1) : Extent codes cnt len mc := by
  obtain ⟨H1, H2⟩ := H
  have z : x.data.size = codes := H1.trans l1
  obtain ⟨-, S0, S1, S2⟩ := S
  rw [z] at b H2 S1 S2
  have big : 1 ≤ mc.toInt.toNat := by
    have := (S1 (f 0) lt).1; rw [H2 _ lt, T.2 _ lt] at this; exact Nat.le_trans (often_pos h1) this
  have m : ms.toNat < codes := by omega
  rcases S2 with q | ⟨q, k, hk, r⟩
  · rw [q] at big; exact absurd big (by decide)
  · refine ⟨by omega, by omega, by rw [e, Nat.add_sub_cancel, ← H2 _ m]; exact q, fun j hj => ?_, S0, k, Nat.lt_of_not_le fun g => ?_, by rw [← H2 k hk]; exact r⟩
    · rw [← H2 j hj]; exact ⟨fun g => (S1 j hj).2 (by omega), (S1 j hj).1⟩
    · rw [(S1 k hk).2 (by omega)] at r; change 0 = _ at r; omega

/-! ### One sequence -/
variable {q s0 s1 s2 s3 : Slice seq} {a b c : UInt8} {j : Nat} {c' : Slice UInt32}
/-- What storing the three codes makes of the sequences. -/
theorem stored (h3 : ∀ k : Nat, s3.data[k]! = if k = j then { s2.data[j]! with mlCode := c } else s2.data[k]!) (h2 : ∀ k : Nat, s2.data[k]! = if k = j then { s1.data[j]! with ofCode := b } else s1.data[k]!)
    (h1 : ∀ k : Nat, s1.data[k]! = if k = j then { s0.data[j]! with llCode := a } else s0.data[k]!) : s3.data[j]! = { s0.data[j]! with llCode := a, mlCode := c, ofCode := b } ∧ ∀ k : Nat, k ≠ j → s3.data[k]! = s0.data[k]! :=
  ⟨by rw [h3, ite_eq_left rfl, h2, ite_eq_left rfl, h1, ite_eq_left rfl], fun k hk => by rw [h3, ite_eq_right hk, h2, ite_eq_right hk, h1, ite_eq_right hk]⟩
theorem at_j {i : Int64} (hi : i < q.len) (h0 : 0 ≤ i.toInt) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) : i.toInt.toNat < q.data.size ∧ (i + 1).toInt.toNat = i.toInt.toNat + 1 := by
  have := up_int hi h0; omega
theorem small_at {i : Int64} (S : small q) (C : coded q s0 i) (hi : i < q.len) (h0 : 0 ≤ i.toInt) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) :
    ((s0.data[i.toInt.toNat]!).litLen.toNat : Int) < 131072 ∧ ((s0.data[i.toInt.toNat]!).matchLen.toNat : Int) < 131072 ∧ ¬ ((s0.data[i.toInt.toNat]!).offset.toNat : Int) = 0 ∧ ((s0.data[i.toInt.toNat]!).offset.toNat : Int) < 2147483648 := by
  have l := (at_j hi h0 z y).1
  rw [C.2.1 _ l]; have := S _ l; dsimp only; omega
theorem s1_at (h1 : ∀ k : Nat, s1.data[k]! = if k = j then { s0.data[j]! with llCode := a } else s0.data[k]!) : (s1.data[j]!).offset = (s0.data[j]!).offset ∧ (s1.data[j]!).matchLen = (s0.data[j]!).matchLen := by rw [h1, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
theorem s2_at (h2 : ∀ k : Nat, s2.data[k]! = if k = j then { s1.data[j]! with ofCode := b } else s1.data[k]!) : (s2.data[j]!).matchLen = (s1.data[j]!).matchLen := by rw [h2, ite_eq_left rfl]
theorem coded_next {i : Int64} (h3 : ∀ k : Nat, s3.data[k]! = if k = i.toInt.toNat then { s2.data[i.toInt.toNat]! with mlCode := c } else s2.data[k]!)
    (h2 : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with ofCode := b } else s1.data[k]!)
    (h1 : ∀ k : Nat, s1.data[k]! = if k = i.toInt.toNat then { s0.data[i.toInt.toNat]! with llCode := a } else s0.data[k]!)
    (z3 : s3.data.size = s2.data.size) (z2 : s2.data.size = s1.data.size) (z1 : s1.data.size = s0.data.size)
    (C : coded q s0 i) (hi : i < q.len) (h0 : 0 ≤ i.toInt) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int))
    (na : namesLL a (s0.data[i.toInt.toNat]!).litLen) (nb : namesOF b (s1.data[i.toInt.toNat]!).offset) (nc : namesML c (s2.data[i.toInt.toNat]!).matchLen) : coded q s3 (i + 1) := by
  obtain ⟨S, D⟩ := stored h3 h2 h1
  obtain ⟨l, u⟩ := at_j hi h0 z y
  obtain ⟨-, C1, C2⟩ := C
  rw [(s1_at h1).1] at nb; rw [s2_at h2, (s1_at h1).2] at nc
  have e := C1 _ l
  refine ⟨by omega, fun k hk => ?_, ?_⟩
  · by_cases g : k = i.toInt.toNat
    · subst g; rw [S, e]
    · rw [D k g]; exact C1 k hk
  · rw [u]; intro k hk
    by_cases g : k = i.toInt.toNat
    · subst g; dsimp only; rw [S]; rw [e] at na nb nc; exact ⟨na, nc, nb⟩
    · dsimp only; rw [D k g]; exact C2 k (by omega)
theorem cleared_start (F : fresh d) : cleared d d 0 := ⟨rfl, F.1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
theorem cleared_next {i n : Int64} (s : ∀ k : Nat, c'.data[k]! = if k = i.toInt.toNat then 0 else f.count.data[k]!) (z : c'.data.size = f.count.data.size) (C : cleared d f i) (hi : i < n) (h0 : 0 ≤ i.toInt) : cleared d { f with count := c' } (i + 1) := by
  have u : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by have := (up_int hi h0).1; omega
  refine ⟨congrArg (fun e : fseEncoder => { e with count := c' }) C.1, z.trans C.2.1, fun k hk => ?_⟩
  rw [u] at hk; dsimp only; rw [s]; split
  · rfl
  · exact C.2.2 k (by omega)
theorem cleared_idx {i n : Int64} (C : cleared d f i) (hi : i < n) (l : n.toInt ≤ 256) : i.toInt < (f.count.data.size : Int) := by rw [C.2.1]; rw [Int64.lt_iff_toInt_lt] at hi; omega
theorem code_idx {x : UInt8} {c : Slice UInt32} (h : c.data.size = 256) : (conv x : Int64).toInt < (c.data.size : Int) := by rw [h]; exact byte_lt x
theorem all_coded {i : Int64} (C : coded q s0 i) (hi : ¬ i < q.len) (h1 : i.toInt ≤ Int64.toInt q.len) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) : i.toInt.toNat = q.data.size := by
  rw [Int64.lt_iff_toInt_lt] at hi; omega
theorem idxLL {i : Int64} (C : cleared d f i) (hi : i < 36) : i.toInt < (f.count.data.size : Int) := cleared_idx C hi (by decide)
theorem roomLL {i : Int64} {x : UInt8} (T : talliedLL d f s0 i) : (f.count.data.size : Int) = 256 ∧ (conv x : Int64).toInt < (f.count.data.size : Int) := ⟨by rw [T.2.1]; rfl, code_idx T.2.1⟩
theorem startLL {i : Int64} (C : cleared d f i) (hi : ¬ i < 36) (h1 : i.toInt ≤ Int64.toInt 36) : talliedLL d f q 0 := by
  refine ⟨C.1, Tallied.start C.2.1 fun c hc => C.2.2 c ?_⟩
  rw [Int64.lt_iff_toInt_lt] at hi; change ¬ _ < (36 : Int) at hi; omega
theorem nextLL {i : Int64} (h3 : ∀ k : Nat, s3.data[k]! = if k = i.toInt.toNat then { s2.data[i.toInt.toNat]! with mlCode := c } else s2.data[k]!)
    (h2 : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with ofCode := b } else s1.data[k]!)
    (h1 : ∀ k : Nat, s1.data[k]! = if k = i.toInt.toNat then { s0.data[i.toInt.toNat]! with llCode := a } else s0.data[k]!)
    (T : talliedLL d f s0 i) (s : ∀ k : Nat, c'.data[k]! = if k = (conv a : Int64).toInt.toNat then f.count.data[(conv a : Int64).toInt.toNat]! + 1 else f.count.data[k]!) (sz : c'.data.size = f.count.data.size)
    (hi : i < q.len) (h0 : 0 ≤ i.toInt) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) (m : (q.data.size : Int) ≤ 65535) : talliedLL d { f with count := c' } s3 (i + 1) := by
  obtain ⟨S, D⟩ := stored h3 h2 h1
  obtain ⟨l, u⟩ := at_j hi h0 z y
  refine ⟨congrArg (fun e : fseEncoder => { e with count := c' }) T.1, ?_⟩
  rw [u]; exact Tallied.next T.2 (fun k hk => by rw [D k (by omega)]) (by rw [S]) (by omega) sz s
theorem doneLL {i : Int64} {x : Slice UInt32} {ms : UInt8} {mc : Int64} (F : finished f e ms mc) (S : topmost x ms mc) (H : tells f.count 36 x) (b : (ms.toNat : Int) < (x.data.size : Int)) (T : talliedLL d f s0 i) (C : coded q s0 i) (hi : ¬ i < q.len) (h1 : i.toInt ≤ Int64.toInt q.len)
    (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) (n1 : 1 ≤ (q.data.size : Int)) : recounted d e ∧ histogramLL e s0 := by
  have w := all_coded C hi h1 z y
  have w' : i.toInt.toNat = s0.data.size := by omega
  obtain ⟨T1, T2⟩ := T
  have N := C.2.2 0 (by omega)
  rw [w'] at T2
  obtain ⟨F1, F2⟩ := F
  have ec : e.count = f.count := (have c := congrArg fseEncoder.count F1; c)
  have em : e.maxCount = mc := (have c := congrArg fseEncoder.maxCount F1; c)
  refine ⟨?_, by rw [ec]; exact T2, by rw [ec, em]; exact ends_of T2 (by omega) (names_lt N.1) rfl H b S F2⟩
  unfold recounted; rw [em, ec]; refine F1.trans ?_; exact congrArg (fun g : fseEncoder => { g with symbolLen := e.symbolLen, maxCount := mc, clearCount := e.clearCount }) T1
theorem idxOF {i : Int64} (C : cleared d f i) (hi : i < 31) : i.toInt < (f.count.data.size : Int) := cleared_idx C hi (by decide)
theorem roomOF {i : Int64} {x : UInt8} (T : talliedOF d f s0 i) : (f.count.data.size : Int) = 256 ∧ (conv x : Int64).toInt < (f.count.data.size : Int) := ⟨by rw [T.2.1]; rfl, code_idx T.2.1⟩
theorem startOF {i : Int64} (C : cleared d f i) (hi : ¬ i < 31) (h1 : i.toInt ≤ Int64.toInt 31) : talliedOF d f q 0 := by
  refine ⟨C.1, Tallied.start C.2.1 fun c hc => C.2.2 c ?_⟩
  rw [Int64.lt_iff_toInt_lt] at hi; change ¬ _ < (31 : Int) at hi; omega
theorem nextOF {i : Int64} (h3 : ∀ k : Nat, s3.data[k]! = if k = i.toInt.toNat then { s2.data[i.toInt.toNat]! with mlCode := c } else s2.data[k]!)
    (h2 : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with ofCode := b } else s1.data[k]!)
    (h1 : ∀ k : Nat, s1.data[k]! = if k = i.toInt.toNat then { s0.data[i.toInt.toNat]! with llCode := a } else s0.data[k]!)
    (T : talliedOF d f s0 i) (s : ∀ k : Nat, c'.data[k]! = if k = (conv b : Int64).toInt.toNat then f.count.data[(conv b : Int64).toInt.toNat]! + 1 else f.count.data[k]!) (sz : c'.data.size = f.count.data.size)
    (hi : i < q.len) (h0 : 0 ≤ i.toInt) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) (m : (q.data.size : Int) ≤ 65535) : talliedOF d { f with count := c' } s3 (i + 1) := by
  obtain ⟨S, D⟩ := stored h3 h2 h1
  obtain ⟨l, u⟩ := at_j hi h0 z y
  refine ⟨congrArg (fun e : fseEncoder => { e with count := c' }) T.1, ?_⟩
  rw [u]; exact Tallied.next T.2 (fun k hk => by rw [D k (by omega)]) (by rw [S]) (by omega) sz s
theorem doneOF {i : Int64} {x : Slice UInt32} {ms : UInt8} {mc : Int64} (F : finished f e ms mc) (S : topmost x ms mc) (H : tells f.count 31 x) (b : (ms.toNat : Int) < (x.data.size : Int)) (T : talliedOF d f s0 i) (C : coded q s0 i) (hi : ¬ i < q.len) (h1 : i.toInt ≤ Int64.toInt q.len)
    (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) (n1 : 1 ≤ (q.data.size : Int)) : recounted d e ∧ histogramOF e s0 := by
  have w := all_coded C hi h1 z y
  have w' : i.toInt.toNat = s0.data.size := by omega
  obtain ⟨T1, T2⟩ := T
  have N := C.2.2 0 (by omega)
  rw [w'] at T2
  obtain ⟨F1, F2⟩ := F
  have ec : e.count = f.count := (have c := congrArg fseEncoder.count F1; c)
  have em : e.maxCount = mc := (have c := congrArg fseEncoder.maxCount F1; c)
  refine ⟨?_, by rw [ec]; exact T2, by rw [ec, em]; exact ends_of T2 (by omega) (names_lt N.2.2) rfl H b S F2⟩
  unfold recounted; rw [em, ec]; refine F1.trans ?_; exact congrArg (fun g : fseEncoder => { g with symbolLen := e.symbolLen, maxCount := mc, clearCount := e.clearCount }) T1
theorem idxML {i : Int64} (C : cleared d f i) (hi : i < 53) : i.toInt < (f.count.data.size : Int) := cleared_idx C hi (by decide)
theorem roomML {i : Int64} {x : UInt8} (T : talliedML d f s0 i) : (f.count.data.size : Int) = 256 ∧ (conv x : Int64).toInt < (f.count.data.size : Int) := ⟨by rw [T.2.1]; rfl, code_idx T.2.1⟩
theorem startML {i : Int64} (C : cleared d f i) (hi : ¬ i < 53) (h1 : i.toInt ≤ Int64.toInt 53) : talliedML d f q 0 := by
  refine ⟨C.1, Tallied.start C.2.1 fun c hc => C.2.2 c ?_⟩
  rw [Int64.lt_iff_toInt_lt] at hi; change ¬ _ < (53 : Int) at hi; omega
theorem nextML {i : Int64} (h3 : ∀ k : Nat, s3.data[k]! = if k = i.toInt.toNat then { s2.data[i.toInt.toNat]! with mlCode := c } else s2.data[k]!)
    (h2 : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with ofCode := b } else s1.data[k]!)
    (h1 : ∀ k : Nat, s1.data[k]! = if k = i.toInt.toNat then { s0.data[i.toInt.toNat]! with llCode := a } else s0.data[k]!)
    (T : talliedML d f s0 i) (s : ∀ k : Nat, c'.data[k]! = if k = (conv c : Int64).toInt.toNat then f.count.data[(conv c : Int64).toInt.toNat]! + 1 else f.count.data[k]!) (sz : c'.data.size = f.count.data.size)
    (hi : i < q.len) (h0 : 0 ≤ i.toInt) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) (m : (q.data.size : Int) ≤ 65535) : talliedML d { f with count := c' } s3 (i + 1) := by
  obtain ⟨S, D⟩ := stored h3 h2 h1
  obtain ⟨l, u⟩ := at_j hi h0 z y
  refine ⟨congrArg (fun e : fseEncoder => { e with count := c' }) T.1, ?_⟩
  rw [u]; exact Tallied.next T.2 (fun k hk => by rw [D k (by omega)]) (by rw [S]) (by omega) sz s
theorem doneML {i : Int64} {x : Slice UInt32} {ms : UInt8} {mc : Int64} (F : finished f e ms mc) (S : topmost x ms mc) (H : tells f.count 53 x) (b : (ms.toNat : Int) < (x.data.size : Int)) (T : talliedML d f s0 i) (C : coded q s0 i) (hi : ¬ i < q.len) (h1 : i.toInt ≤ Int64.toInt q.len)
    (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) (n1 : 1 ≤ (q.data.size : Int)) : recounted d e ∧ histogramML e s0 := by
  have w := all_coded C hi h1 z y
  have w' : i.toInt.toNat = s0.data.size := by omega
  obtain ⟨T1, T2⟩ := T
  have N := C.2.2 0 (by omega)
  rw [w'] at T2
  obtain ⟨F1, F2⟩ := F
  have ec : e.count = f.count := (have c := congrArg fseEncoder.count F1; c)
  have em : e.maxCount = mc := (have c := congrArg fseEncoder.maxCount F1; c)
  refine ⟨?_, by rw [ec]; exact T2, by rw [ec, em]; exact ends_of T2 (by omega) (names_lt N.2.1) rfl H b S F2⟩
  unfold recounted; rw [em, ec]; refine F1.trans ?_; exact congrArg (fun g : fseEncoder => { g with symbolLen := e.symbolLen, maxCount := mc, clearCount := e.clearCount }) T1
theorem coded_start : coded q q 0 := ⟨rfl, fun k _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
theorem coded_all {i : Int64} (C : coded q s0 i) (hi : ¬ i < q.len) (h1 : i.toInt ≤ Int64.toInt q.len) (z : (s0.data.size : Int) = Int64.toInt q.len) (y : (s0.data.size : Int) = (q.data.size : Int)) : allCoded q s0 := by
  have e := all_coded C hi h1 z y
  unfold coded at C; rw [e] at C; exact C
theorem len_ne (h : q.len = 0) (h1 : 1 ≤ (q.data.size : Int)) (h2 : (q.data.size : Int) ≤ 65535) : False := by
  have := congrArg Int64.toInt h
  have e := len_int q
  change _ = (0 : Int) at this; omega
theorem head36 {x : Slice UInt32} (h : (x.data.size : Int) = ((36 : UInt16).toNat : Int)) : 1 ≤ (x.data.size : Int) ∧ (x.data.size : Int) ≤ 256 := by rw [h]; decide
theorem head31 {x : Slice UInt32} (h : (x.data.size : Int) = ((31 : UInt16).toNat : Int)) : 1 ≤ (x.data.size : Int) ∧ (x.data.size : Int) ≤ 256 := by rw [h]; decide
theorem head53 {x : Slice UInt32} (h : (x.data.size : Int) = ((53 : UInt16).toNat : Int)) : 1 ≤ (x.data.size : Int) ∧ (x.data.size : Int) ≤ 256 := by rw [h]; decide
set_option maxHeartbeats 0 in
theorem blockEnc.genCodes.correct : blockEnc.genCodes.spec := by
  intro _ q l o m
  vcgen [blockEnc.genCodes]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals (try subst_vars)
  all_goals first
    | with_reducible exact up_low a! a!
    | with_reducible exact up_high a! a!
    | with_reducible exact up_less a! a!
    | with_reducible contradiction
    | with_reducible exact (len_ne a! a! a!).elim
    | with_reducible exact coded_start
    | with_reducible exact coded_all a! a! a! a! a!
    | with_reducible exact (head36 a!).1
    | with_reducible exact (head36 a!).2
    | with_reducible exact (head31 a!).1
    | with_reducible exact (head31 a!).2
    | with_reducible exact (head53 a!).1
    | with_reducible exact (head53 a!).2
    | with_reducible exact cleared_start a!
    | with_reducible exact cleared_next a! a! a! a! a!
    | with_reducible exact coded_next a! a! a! a! a! a! a! a! a! a! a! a! a! a!
    | with_reducible exact idxLL a! a!
    | with_reducible exact startLL a! a! a!
    | with_reducible exact nextLL a! a! a! a! a! a! a! a! a! a! a!
    | with_reducible exact (doneLL a! a! a! a! a! a! a! a! a! a! a!).1
    | with_reducible exact (doneLL a! a! a! a! a! a! a! a! a! a! a!).2
    | with_reducible exact (roomLL (x := 0) a!).1
    | with_reducible exact (roomLL a!).2
    | with_reducible exact idxOF a! a!
    | with_reducible exact startOF a! a! a!
    | with_reducible exact nextOF a! a! a! a! a! a! a! a! a! a! a!
    | with_reducible exact (doneOF a! a! a! a! a! a! a! a! a! a! a!).1
    | with_reducible exact (doneOF a! a! a! a! a! a! a! a! a! a! a!).2
    | with_reducible exact (roomOF (x := 0) a!).1
    | with_reducible exact (roomOF a!).2
    | with_reducible exact idxML a! a!
    | with_reducible exact startML a! a! a!
    | with_reducible exact nextML a! a! a! a! a! a! a! a! a! a! a!
    | with_reducible exact (doneML a! a! a! a! a! a! a! a! a! a! a!).1
    | with_reducible exact (doneML a! a! a! a! a! a! a! a! a! a! a!).2
    | with_reducible exact (roomML (x := 0) a!).1
    | with_reducible exact (roomML a!).2
    | with_reducible exact (small_at a! a! a! a! a! a!).1
    | (rw [(s1_at a!).1]; with_reducible first | exact (small_at a! a! a! a! a! a!).2.2.1 | exact (small_at a! a! a! a! a! a!).2.2.2)
    | (rw [s2_at a!, (s1_at a!).2]; with_reducible exact (small_at a! a! a! a! a! a!).2.1)
    | c_num
go_spec blockEnc.genCodes.correct

/-! ### `chooseComp` can take the histograms -/
/-- `encodeBlock` passes the code of the first sequence as the one to use if all have the same. -/
theorem ready_of {p : Zstd.Seq.Part} {f : Nat → Nat} {n : Nat} {v : UInt8} (H : Histogram p f n d.count d.symbolLen d.maxCount) (F : d.norm.data.size = 256) (lt : ∀ k, k < n → f k < Zstd.Dec.codes p)
    (h1 : 1 ≤ n) (h2 : n ≤ 65535) (i' : i.toInt = n) (v0 : v.toNat = f 0) : histogram d i ∧ topped d ∧ peaked d ∧ counts d v := by
  obtain ⟨⟨z, T⟩, l1, l2, top, E, m0, k, hk, m⟩ := H
  have c53 : Zstd.Dec.codes p ≤ 53 := by cases p <;> decide
  have pos : 1 ≤ (d.count.data[f 0]!).toNat := by rw [T _ (lt 0 h1)]; exact often_pos h1
  have ne : d.count.data[f 0]! ≠ 0 := fun q => by rw [q] at pos; exact absurd pos (by decide)
  have l0 : f 0 < d.symbolLen.toNat := Nat.lt_of_not_le fun g => ne ((E _ (lt 0 h1)).1 g)
  refine ⟨⟨F, z, l1, by omega, by omega, by omega, ?_⟩, top, ⟨m0, k, hk, m⟩, by rw [v0]; exact l0, by rw [v0]; exact ne⟩
  rw [i', Int.toNat_natCast, ← tally_all lt]
  exact (upto_beyond (fun j a b => by show (d.count.data[j]!).toNat = 0; rw [(E j b).1 a]; rfl) l2).symm.trans (upto_congr fun j hj => T j hj)
theorem ready_all (A : allCoded q s0) (h1 : 1 ≤ q.data.size) (h2 : q.data.size ≤ 65535) (i' : i.toInt = q.data.size) :
    (histogramLL d s0 → d.norm.data.size = 256 → histogram d i ∧ topped d ∧ peaked d ∧ counts d (s0.data[0]!).llCode) ∧
    (histogramOF d s0 → d.norm.data.size = 256 → histogram d i ∧ topped d ∧ peaked d ∧ counts d (s0.data[0]!).ofCode) ∧
    (histogramML d s0 → d.norm.data.size = 256 → histogram d i ∧ topped d ∧ peaked d ∧ counts d (s0.data[0]!).mlCode) := by
  obtain ⟨z, -, N⟩ := A
  rw [← z] at h1 h2 i' N
  exact ⟨fun H F => ready_of H F (fun k hk => names_lt (N k hk).1) h1 h2 i' rfl, fun H F => ready_of H F (fun k hk => names_lt (N k hk).2.2) h1 h2 i' rfl, fun H F => ready_of H F (fun k hk => names_lt (N k hk).2.1) h1 h2 i' rfl⟩
end encgo
