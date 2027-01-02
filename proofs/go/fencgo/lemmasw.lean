import fencgo.lemmast
import fencgo.lemmass
import Bridge.WrittenCount
/-! What `writeCount` needs: the steps of `Bridge/WrittenCount.lean` in Go's numbers. -/
open Go2Lean Bridge Zstd.Written Zstd.Fse
namespace fencgo
variable {s d : Scratch} {i i' j : UInt16} {most t r : Int16} {prev : Bool} {c c' x : UInt32} {n n' o m : UInt64} {out out1 out2 : Slice UInt8} {k : Nat}
theorem get_list (k : Nat) (a : Slice UInt8) (h : k < a.data.size) : (nats a)[k]'(by simpa using h) = (a.data[k]!).toNat := by simp [h]
/-- Go writes 16 bits as two bytes. -/
theorem put_two (h1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = (conv o : Int64).toInt.toNat then conv c else out.data[k]!)
    (h2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = (conv (o + 1) : Int64).toInt.toNat then conv (c >>> 8) else out1.data[k]!) (room : o.toNat + 2 ≤ out.data.size) :
    (nats out2).take (o.toNat + 2) = (nats out).take o.toNat ++ bytes c.toNat 2 := by
  have z := out.size_lt
  have o1 : (o + 1).toNat = o.toNat + 1 := by rw [UInt64.toNat_add]; show (o.toNat + 1) % 2 ^ 64 = _; omega
  rw [conv64_i (by omega), Int.toNat_natCast] at g1
  rw [conv64_i (by rw [o1]; omega), o1, Int.toNat_natCast] at g2
  refine List.ext_getElem (by simp [bytes_length]; omega) fun k a b => ?_
  have hk : k < o.toNat + 2 := by simp at a; omega
  rw [List.getElem_take, get_list k out2 (by omega), g2 k]
  by_cases q : k < o.toNat
  · rw [ite_eq_right (by omega), g1 k, ite_eq_right (by omega), List.getElem_append_left (by simp; omega), List.getElem_take, get_list k out (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    have l : ((nats out).take o.toNat).length = o.toNat := by simp; omega
    simp only [l]
    obtain rfl | rfl : k = o.toNat ∨ k = o.toNat + 1 := by omega
    · rw [ite_eq_right (by omega), g1 _, ite_eq_left rfl]; simp [bytes, conv32_8]
    · rw [ite_eq_left rfl, conv32_8, shr32]; simp [bytes, show o.toNat + 1 - o.toNat = 1 by omega]
theorem weights.nums (hv : valid d) (hw : weights d) : (d.actualTableLog.toNat = 5 ∨ d.actualTableLog.toNat = 6) ∧ d.symbolLen.toNat ≤ 12 ∧ 1 ≤ d.symbolLen.toNat ∧ (probs d).length = d.symbolLen.toNat ∧ d.norm.data.size = 256 := by
  rw [valid_e] at hv
  obtain ⟨a, b, c, e, f, g⟩ := hv.nums
  exact ⟨by have := hw.2.1; change 5 ≤ d.actualTableLog.toNat at e; omega, hw.1, b, g, a⟩
/-- `x` in `m` bits more. -/
theorem added_of (h : c.toNat < 2 ^ n.toNat) (hx : x.toNat < 2 ^ m.toNat) (l : n.toNat + m.toNat ≤ 32) (h0 : n.toNat < 32) {bs : List Nat} :
    (⟨c.toNat, n.toNat, bs⟩ : Bits).Added ⟨(c + if n.toNat < 32 then x <<< UInt32.ofNat n.toNat else 0).toNat, (n + m).toNat, bs⟩ x.toNat m.toNat := by
  have p : x.toNat * 2 ^ n.toNat + c.toNat < 2 ^ 32 := by
    have := put_lt (v := x.toNat) (n := m.toNat) h
    unfold put at this; rw [Nat.mod_eq_of_lt hx] at this
    have := Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (show 0 < 2 by decide) l)
    omega
  refine ⟨rfl, by show (n + m).toNat = n.toNat + m.toNat; rw [UInt64.toNat_add]; omega, ?_⟩
  show (c + _).toNat = put c.toNat n.toNat x.toNat m.toNat
  unfold put
  rw [ite_eq_left h0, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show n.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt h0, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show x.toNat * 2 ^ n.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
/-- 16 bits go to the buffer. -/
theorem flush_two (h : counting d i most prev c n out o) (h1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = (conv o : Int64).toInt.toNat then conv c else out.data[k]!)
    (h2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = (conv (o + 1) : Int64).toInt.toNat then conv (c >>> 8) else out1.data[k]!) (room : o.toNat + 2 ≤ out.data.size)
    (hn : 16 < n.toNat) : counting d i most prev (c >>> 16) (n - 16) out2 (o + 2) ∧ (n - 16).toNat = n.toNat - 16 ∧ (o + 2).toNat = o.toNat + 2 := by
  have z := out.size_lt
  have o2 : (o + 2).toNat = o.toNat + 2 := by rw [UInt64.toNat_add]; show (o.toNat + 2) % 2 ^ 64 = _; omega
  have n2 : (n - 16).toNat = n.toNat - 16 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 16 ≤ n.toNat; omega))
  refine ⟨⟨h.1.moved (Bits.moved_of (k := 2) (by show 16 ≤ n.toNat; omega) ?_ n2 ?_), by rw [o2, h2, h1]; exact room, h.2.2⟩, n2, o2⟩
  · show (nats out2).take (o + 2).toNat = _; rw [o2]; exact put_two h1 g1 h2 g2 room
  · show (c >>> 16).toNat = c.toNat / 2 ^ 16; rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
/-! ### Numbers -/
theorem convi_16i {x : Int64} (h0 : -32768 ≤ x.toInt) (h : x.toInt < 32768) : (conv x : Int16).toInt = x.toInt := by
  show (Int16.ofInt x.toInt).toInt = _; rw [Int16.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int16.size] <;> omega
theorem twice16 {t : Int16} (h0 : 0 ≤ t.toInt) (h : t.toInt < 16384) : (2 * t).toInt = 2 * t.toInt := by
  rw [Int16.toInt_mul, show (2 : Int16).toInt = 2 from rfl, Int.bmod_eq_of_le] <;> omega
theorem size_int (hv : valid d) (hw : weights d) : (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0).toInt = ((2 ^ d.actualTableLog.toNat : Nat) : Int) :=
  shift_int (by have := hw.2.1; omega)
theorem top_int (hv : valid d) (hw : weights d) : (conv ((if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) + 1) : Int16).toInt = ((2 ^ d.actualTableLog.toNat + 1 : Nat) : Int) ∧
    (conv (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) : Int16).toInt = ((2 ^ d.actualTableLog.toNat : Nat) : Int) := by
  have e := size_int hv hw
  generalize (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) = y at *
  have b0 := Nat.two_pow_pos d.actualTableLog.toNat
  have b : 2 ^ d.actualTableLog.toNat ≤ 64 := by rcases (hw.nums hv).1 with h | h <;> rw [h] <;> decide
  have y1 : (y + 1).toInt = y.toInt + 1 := next_int (by omega) (by omega)
  exact ⟨by rw [convi_16i (by omega) (by omega)]; omega, by rw [convi_16i (by omega) (by omega)]; omega⟩
theorem header_int (hv : valid d) (hw : weights d) : (((conv d.symbolLen : Int64) * conv d.actualTableLog + 4 + 2) >>> 3 + 3).toInt = (((d.symbolLen.toNat * d.actualTableLog.toNat + 4 + 2) / 8 + 3 : Nat) : Int) := by
  obtain ⟨h1, h2, h3, -, -⟩ := hw.nums hv
  have a := conv16_i d.symbolLen
  have b := conv8_i d.actualTableLog
  generalize (conv d.symbolLen : Int64) = x at *
  generalize (conv d.actualTableLog : Int64) = y at *
  generalize d.symbolLen.toNat = m at *
  generalize d.actualTableLog.toNat = l at *
  have x' : x = Int64.ofNat m := Int64.toInt_inj.1 (by rw [a, Int64.toInt_ofNat_of_lt (by omega)])
  have y' : y = Int64.ofNat l := Int64.toInt_inj.1 (by rw [b, Int64.toInt_ofNat_of_lt (by omega)])
  subst x' y'
  have k : ∀ m : Fin 13, ∀ l : Fin 7, ((Int64.ofNat m.val * Int64.ofNat l.val + 4 + 2) >>> 3 + 3).toInt = (((m.val * l.val + 4 + 2) / 8 + 3 : Nat) : Int) := by decide +kernel
  exact k ⟨m, by omega⟩ ⟨l, by omega⟩

/-! ### The steps -/
theorem counting_start (hv : valid d) (hw : weights d) : counting d 0 (conv ((if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) + 1)) false (conv (d.actualTableLog - 5)) 4 out 0 := by
  have t := (top_int hv hw).1
  obtain ⟨h1, -⟩ := hw.nums hv
  have b0 := Nat.two_pow_pos d.actualTableLog.toNat
  refine ⟨?_, Nat.zero_le _, by omega⟩
  rw [t, Int.toNat_natCast]
  refine Counting.start (by omega) ?_
  have : (conv (d.actualTableLog - 5) : UInt32).toNat = d.actualTableLog.toNat - 5 := by
    rw [conv8_32]; exact UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 5 ≤ _; omega))
  rw [this]; rfl
theorem space_start (hv : valid d) (hw : weights d) : space d 0 (conv ((if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) + 1)) false 4 0 := by
  show Space _ 0 4 _ 0 0
  rw [(top_int hv hw).1, Int.toNat_natCast]; exact Space.start
theorem power_start (hv : valid d) (hw : weights d) : power (conv (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0)) (conv (d.actualTableLog + 1)) := by
  obtain ⟨h1, -⟩ := hw.nums hv
  refine ⟨_, by omega, (top_int hv hw).2, ?_⟩
  rw [conv8_64, UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
theorem roomy_of (hv : valid d) (hw : weights d) (h : (out.data.size : Int) = (((conv d.symbolLen : Int64) * conv d.actualTableLog + 4 + 2) >>> 3 + 3).toInt) : roomy d out := by
  rw [header_int hv hw] at h; exact Int.ofNat.inj h
theorem roomy.size (h : roomy d out) (e : out1.data.size = out.data.size) : roomy d out1 := e.trans h
theorem counting.le (h : counting d i most prev c n out o) : i.toNat ≤ (probs d).length := h.1.le
theorem zeros.nums (h : zeros d i j) : i.toNat ≤ j.toNat ∧ j.toNat ≤ d.symbolLen.toNat := ⟨h.1, h.2.1⟩
theorem zeros_none (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) : zeros d i i := by
  have := h.le; rw [(hw.nums hv).2.2.2.1] at this
  exact ⟨Nat.le_refl _, this, fun k a b => absurd b (by omega)⟩
theorem lt16 {a b : Int16} : a < b ↔ a.toInt < b.toInt := Int16.lt_iff_toInt_lt
/-- The next code that is not 0 comes before the end. -/
theorem zeros.lt (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) (h1 : 1 < most) (z : zeros d i j) : j.toNat < d.symbolLen.toNat := by
  have l := (hw.nums hv).2.2.2.1
  rw [← l]
  have : 1 < most.toInt := lt16.1 h1
  exact h.1.zeros (by omega) hv.2.2 z.1 (by have := z.2.1; change _ ≤ (probs d).length; omega) z.2.2
theorem norm_at (hv : valid d) (h : i.toNat < d.symbolLen.toNat) : (probs d).getD i.toNat 0 = (d.norm.data[(conv i : Int64).toInt.toNat]!).toInt := by
  rw [conv16_i, Int.toNat_natCast]; exact encgo.pr_get (d := enc d) hv h
theorem index_at (hv : valid d) (hw : weights d) (h : i.toNat < d.symbolLen.toNat) : 0 ≤ (conv i : Int64).toInt ∧ (conv i : Int64).toInt < d.norm.data.size := by
  obtain ⟨-, h2, -, -, h5⟩ := hw.nums hv
  rw [conv16_i, h5]; omega
theorem succ16 (h : i.toNat ≤ 300) : (i + 1).toNat = i.toNat + 1 := by rw [UInt16.toNat_add]; show (_ + 1) % 65536 = _; omega
theorem zeros_next (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) (h1 : 1 < most) (z : zeros d i j) (e : d.norm.data[(conv j : Int64).toInt.toNat]! = 0) : zeros d i (j + 1) := by
  have l := z.lt hv hw h h1
  have w := (hw.nums hv).2.1
  obtain ⟨a, b, f⟩ := z
  refine ⟨by rw [succ16 (by omega)]; omega, by rw [succ16 (by omega)]; omega, fun k x y => ?_⟩
  rw [succ16 (by omega)] at y
  by_cases q : k = j.toNat
  · rw [q]; exact (norm_at hv l).trans (by rw [e]; rfl)
  · exact f k x (by omega)
theorem no_24 (hv : valid d) (hw : weights d) (z : zeros d i j) (h : i + 24 ≤ j) : False := by
  have w := (hw.nums hv).2.1
  have := z.2.1; have := z.1
  have := UInt16.le_iff_toNat_le.1 h
  rw [UInt16.toNat_add] at this; change (i.toNat + 24) % 65536 ≤ _ at this; omega
theorem three_nums (hw : weights d) (z : zeros d i j) (h : i + 3 ≤ j) : (i + 3).toNat = i.toNat + 3 ∧ i.toNat + 3 ≤ j.toNat ∧ j.toNat ≤ 12 := by
  have := z.2.1; have := z.1; have := hw.1
  have := UInt16.le_iff_toNat_le.1 h
  have e : (i + 3).toNat = (i.toNat + 3) % 65536 := by rw [UInt16.toNat_add]; rfl
  omega
theorem add2 (h : n.toNat ≤ 1000) : (n + 2).toNat = n.toNat + 2 := by rw [UInt64.toNat_add]; show (_ + 2) % 2 ^ 64 = _; omega
theorem three_of (hv : valid d) (hw : weights d) (h : counting d i most true c n out o) (p : space d i most true n o) (z : zeros d i j) (hn : (n.toNat : Int) + j.toNat ≤ i.toNat + 28) (h3 : i + 3 ≤ j) :
    counting d (i + 3) most true (c + if n.toNat < 32 then 3 <<< UInt32.ofNat n.toNat else 0) (n + 2) out o ∧ space d (i + 3) most true (n + 2) o ∧ zeros d (i + 3) j := by
  obtain ⟨e, a, b⟩ := three_nums hw z h3
  have l := (hw.nums hv).2.2.2.1
  have L5 := (hw.nums hv).1
  have m := add2 (n := n) (by omega)
  refine ⟨⟨?_, h.2⟩, ?_, by rw [e]; exact a, z.2.1, fun k x y => z.2.2 k (by omega) y⟩
  · rw [e]
    exact h.1.three (added_of (m := 2) (x := 3) h.1.ok.1 (by decide) (by show n.toNat + 2 ≤ 32; omega) (by omega)) (by have := z.2.1; change _ ≤ (probs d).length; omega) fun k x y => z.2.2 k x (by omega)
  · show Space _ (i + 3).toNat (8 * o.toNat + (n + 2).toNat) _ 1 0
    rw [e, m]; exact Space.three p (by omega)

/-- What holds before each number: no zeros are owed. With `b` = 1 their bits are just written, and the next code is not 0. -/
def mid (d : Scratch) (i : UInt16) (most : Int16) (c : UInt32) (n : UInt64) (out : Slice UInt8) (o : UInt64) : Prop :=
  counting d i most false c n out o ∧ roomy d out ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 16 ∧ i.toNat < d.symbolLen.toNat ∧
  ∃ b, b ≤ 1 ∧ Space d.actualTableLog.toNat i.toNat (8 * o.toNat + n.toNat) most.toInt.toNat 0 b ∧ (b = 0 ∨ (probs d).getD i.toNat 0 ≠ 0)
theorem mid_none {j' : UInt16} {c' : UInt32} {n' o' : UInt64} {out' : Slice UInt8} (e : ¬ prev = true) (h : counting d i most prev c n out o) (e1 : j' = i) (e2 : c' = c) (e3 : n' = n) (e4 : o' = o) (e5 : out' = out)
    (p : space d i most prev n o) (r : roomy d out) (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) (h1 : 1 < most) (hv : valid d) (hw : weights d) : mid d j' most c' n' out' o' := by
  subst e1 e2 e3 e4 e5
  obtain rfl : prev = false := by simpa using e
  exact ⟨h, r, by omega, by omega, (zeros_none hv hw h).lt hv hw h h1, 0, by omega, p, Or.inl rfl⟩
/-- The last zeros. -/
theorem last_of (hv : valid d) (hw : weights d) (h : counting d i most true c n out o) (p : space d i most true n o) (z : zeros d i j) (hn : (n.toNat : Int) + j.toNat ≤ i.toNat + 28) (h3 : ¬ i + 3 ≤ j) :
    counting d j most false (c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) (n + 2) out o ∧ Space d.actualTableLog.toNat j.toNat (8 * o.toNat + (n + 2).toNat) most.toInt.toNat 0 1 ∧ (n + 2).toNat = n.toNat + 2 ∧
    n.toNat ≤ 28 := by
  have l := (hw.nums hv).2.2.2.1
  have w := (hw.nums hv).2.1
  have a := z.1; have b := z.2.1
  have m := add2 (n := n) (by omega)
  have q : j.toNat < i.toNat + 3 := by
    have := mt UInt16.le_iff_toNat_le.2 h3
    have e : (i + 3).toNat = (i.toNat + 3) % 65536 := by rw [UInt16.toNat_add]; rfl
    omega
  have e : (conv (j - i) : UInt32).toNat = j.toNat - i.toNat := by rw [conv16_32]; exact UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 a)
  refine ⟨⟨?_, h.2⟩, by rw [m]; exact Space.last p a, m, by omega⟩
  have q := added_of (n := n) (m := 2) (x := conv (j - i)) (c := c) (bs := (nats out).take o.toNat) h.1.ok.1 (by rw [e]; show _ < 4; omega) (by show n.toNat + 2 ≤ 32; omega) (by omega)
  rw [e] at q
  exact h.1.last q a (by omega) (by change _ ≤ (probs d).length; omega) z.2.2
theorem last_room (h16 : 16 < n + 2) (h3 : ¬ i + 3 ≤ j) (h : counting d i most true c n out o) (p : space d i most true n o) (r : roomy d out) (z : zeros d i j) (hn : (n.toNat : Int) + j.toNat ≤ i.toNat + 28) (hv : valid d) (hw : weights d) :
    o.toNat + 2 ≤ out.data.size := by
  obtain ⟨a, b, -⟩ := last_of hv hw h p z hn h3
  obtain ⟨L5, w, -⟩ := hw.nums hv
  rw [show out.data.size = _ from r]; exact b.room L5 z.2.1 w (Nat.le_refl _) (UInt64.lt_iff_toNat_lt.1 h16)
theorem mid_stay {j' : UInt16} {c' : UInt32} {n' o' : UInt64} {out' : Slice UInt8} (e2 : c' = c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) (e1 : j' = j) (e3 : n' = n + 2)
    (h : counting d i most true c n out o) (e4 : o' = o) (e5 : out' = out) (p : space d i most true n o) (r : roomy d out) (z : zeros d i j) (hn : (n.toNat : Int) + j.toNat ≤ i.toNat + 28) (h3 : ¬ i + 3 ≤ j)
    (h16 : ¬ 16 < n + 2) (h1 : 1 < most) (x0 : ¬ d.norm.data[(conv j : Int64).toInt.toNat]! = 0) (hv : valid d) (hw : weights d) : mid d j' most c' n' out' o' := by
  subst e1 e2 e3 e4 e5
  obtain ⟨a, b, m, -⟩ := last_of hv hw h p z hn h3
  have l := z.lt hv hw h h1
  have := mt UInt64.lt_iff_toNat_lt.2 h16
  refine ⟨a, r, by omega, by change ¬ 16 < _ at this; omega, l, 1, by omega, b, Or.inr fun x => x0 (Int16.toInt_inj.1 ((norm_at hv l).symm.trans x))⟩
theorem mid_flush {j' : UInt16} {c' : UInt32} {n' o' : UInt64} {out' : Slice UInt8} (e2 : c' = (c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) >>> 16) (e1 : j' = j) (e3 : n' = n + 2 - 16) (e4 : o' = o + 2) (e5 : out' = out2)
    (s2 : out2.data.size = out1.data.size) (s1 : out1.data.size = out.data.size) (h : counting d i most true c n out o)
    (g1 : ∀ k : Nat, out1.data[k]! = if k = (conv o : Int64).toInt.toNat then conv (c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) else out.data[k]!)
    (g2 : ∀ k : Nat, out2.data[k]! = if k = (conv (o + 1) : Int64).toInt.toNat then conv ((c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) >>> 8) else out1.data[k]!)
    (p : space d i most true n o) (r : roomy d out) (z : zeros d i j) (hn : (n.toNat : Int) + j.toNat ≤ i.toNat + 28) (h3 : ¬ i + 3 ≤ j)
    (h16 : 16 < n + 2) (h1 : 1 < most) (x0 : ¬ d.norm.data[(conv j : Int64).toInt.toNat]! = 0) (hv : valid d) (hw : weights d) : mid d j' most c' n' out' o' := by
  subst e1 e2 e3 e4 e5
  have q := last_room h16 h3 h p r z hn hv hw
  obtain ⟨a, b, m, f⟩ := last_of hv hw h p z hn h3
  have l := z.lt hv hw h h1
  have h16 : 16 < (n + 2).toNat := UInt64.lt_iff_toNat_lt.1 h16
  obtain ⟨t1, t2, t3⟩ := flush_two a s1 g1 s2 g2 q h16
  refine ⟨t1, r.size (s2.trans s1), by omega, by omega, l, 1, by omega, ?_, Or.inr fun x => x0 (Int16.toInt_inj.1 ((norm_at hv l).symm.trans x))⟩
  rw [t2, t3, show 8 * (o.toNat + 2) + ((n + 2).toNat - 16) = 8 * o.toNat + (n + 2).toNat by omega]; exact b
/-- One number. `x` is what Go adds, `n'` how many bits wait then, and `r` what is left. -/
theorem step_of (h : mid d i most c n out o) {y : Int16}
    (hy : t ≤ d.norm.data[(conv i : Int64).toInt.toNat]! + 1 ∧ y = d.norm.data[(conv i : Int64).toInt.toNat]! + 1 + (2 * t - 1 - most) ∨ ¬ t ≤ d.norm.data[(conv i : Int64).toInt.toNat]! + 1 ∧ y = d.norm.data[(conv i : Int64).toInt.toNat]! + 1)
    (hn : y < 2 * t - 1 - most ∧ n' = n + m - 1 ∨ ¬ y < 2 * t - 1 - most ∧ n' = n + m)
    (hr : d.norm.data[(conv i : Int64).toInt.toNat]! < 0 ∧ r = most + d.norm.data[(conv i : Int64).toInt.toNat]! ∨ ¬ d.norm.data[(conv i : Int64).toInt.toNat]! < 0 ∧ r = most - d.norm.data[(conv i : Int64).toInt.toNat]!)
    (h1 : 1 < most) (pw : power t m) (t1 : t.toInt ≤ most.toInt) (t2 : most.toInt < 2 * t.toInt) (hv : valid d) (hw : weights d) :
    (counting d (i + 1) r (decide (y = 1)) (c + if n.toNat < 32 then conv y <<< UInt32.ofNat n.toNat else 0) n' out o ∧ space d (i + 1) r (decide (y = 1)) n' o) ∧ roomy d out ∧ 1 ≤ r.toInt ∧ r.toInt < 2 * t.toInt ∧
      1 ≤ n'.toNat ∧ n'.toNat ≤ 32 ∧ i.toNat < 12 := by
  obtain ⟨⟨g, go, -⟩, ro, n1, n2, l, b, hb, sp, nz⟩ := h
  obtain ⟨L5, w, -, len, -⟩ := hw.nums hv
  obtain ⟨k, k9, tk, mk⟩ := pw
  have e := norm_at hv l
  generalize d.norm.data[(conv i : Int64).toInt.toNat]! = p at *
  have hi : i.toNat < (probs d).length := by omega
  have ge : -1 ≤ (probs d).getD i.toNat 0 := hv.2.2.ge _
  have fit : first (probs d) i.toNat + cells ((probs d).getD i.toNat 0) ≤ _ := hv.2.2.first_fit hi
  have left : most.toInt.toNat + first (probs d) i.toNat = 2 ^ d.actualTableLog.toNat + 1 := g.left
  rw [e] at ge fit
  have b64 : 2 ^ d.actualTableLog.toNat ≤ 64 := by rcases L5 with h | h <;> rw [h] <;> decide
  have h1 : 1 < most.toInt := lt16.1 h1
  have hc : cells p.toInt = if p.toInt = -1 then 1 else p.toInt.toNat := rfl
  have pk := Nat.two_pow_pos k
  have cp : p.toInt ≤ 64 := by split at hc <;> omega
  have a1 : (p + 1).toInt = p.toInt + 1 := add16 (by show _ ≤ _ + (1 : Int); split at hc <;> omega) (by show _ + (1 : Int) < _; split at hc <;> omega)
  have a2 : (2 * t).toInt = 2 * t.toInt := twice16 (by omega) (by split at hc <;> omega)
  have a3 : (2 * t - 1).toInt = 2 * t.toInt - 1 := by rw [sub16, a2]; rfl; all_goals (rw [a2]; show _; first | (show _ ≤ _ - (1 : Int); omega) | (show _ - (1 : Int) < _; omega))
  have a4 : (2 * t - 1 - most).toInt = 2 * t.toInt - 1 - most.toInt := by rw [sub16, a3] <;> rw [a3] <;> omega
  have r1 : r.toInt.toNat = most.toInt.toNat - cells p.toInt ∧ 1 ≤ r.toInt ∧ r.toInt ≤ most.toInt := by
    rcases hr with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have q : p.toInt < 0 := lt16.1 q
      rw [add16 (by omega) (by omega)]; split at hc <;> omega
    · have q : ¬ p.toInt < 0 := fun x => q (lt16.2 x)
      rw [sub16 (by omega) (by omega)]; split at hc <;> omega
  have yv : y.toInt.toNat = (let max := 2 * 2 ^ k - 1 - most.toInt.toNat; let u := (p.toInt + 1).toNat; if 2 ^ k ≤ u then u + max else u) ∧ 0 ≤ y.toInt ∧ y.toInt ≤ 200 := by
    dsimp only
    rcases hy with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have q := Int16.le_iff_toInt_le.1 q
      rw [a1] at q
      have y1 : (p + 1 + (2 * t - 1 - most)).toInt = p.toInt + 1 + (2 * t.toInt - 1 - most.toInt) := by
        rw [add16 (by rw [a1, a4]; split at hc <;> omega) (by rw [a1, a4]; split at hc <;> omega), a1, a4]
      rw [ite_eq_left (by omega), y1]; split at hc <;> omega
    · have q := mt Int16.le_iff_toInt_le.2 q
      rw [a1] at q
      rw [ite_eq_right (by omega), a1]; split at hc <;> omega
  have k6 : k ≤ 6 := by
    by_cases q : k ≤ 6
    · exact q
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 7 ≤ k by omega); split at hc <;> omega
  have mn : (n + m).toNat = n.toNat + (k + 1) := by rw [UInt64.toNat_add, mk]; omega
  obtain ⟨q, nv, q1⟩ : ∃ q, n'.toNat = n.toNat + q ∧ q = if y.toInt.toNat < 2 * 2 ^ k - 1 - most.toInt.toNat then k else k + 1 := by
    rcases hn with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have z := lt16.1 z
      rw [a4] at z
      exact ⟨k, by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 1 ≤ _; omega)), mn]; show _ - 1 = _; omega, (ite_eq_left (by omega)).symm⟩
    · have z := mt lt16.2 z
      rw [a4] at z
      exact ⟨k + 1, mn, (ite_eq_right (by omega)).symm⟩
  have one : (y = 1) ↔ p.toInt = 0 := by
    rw [← Int16.toInt_inj]; show y.toInt = 1 ↔ _
    have yv := yv
    have k0 : k = 0 → False := by rintro rfl; simp only [Nat.pow_zero] at *; omega
    have k2 : 2 ≤ 2 ^ k := by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := Nat.pos_of_ne_zero k0; omega⟩; rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
    dsimp only at yv
    split at yv <;> omega
  have lt : y.toInt.toNat < 2 ^ q := by
    have := (Zstd.Input.number_bits (most := most.toInt.toNat) (v := (p.toInt + 1).toNat) (k := k) (by omega) (by omega) (by split at hc <;> omega)).2
    dsimp only at this yv
    rw [← yv.1, ← q1] at this; exact this
  have cy : (conv y : UInt32).toNat = y.toInt.toNat := conv16i_32 yv.2.1
  have s1 : (i + 1).toNat = i.toNat + 1 := succ16 (by omega)
  have q7 : q ≤ 7 := by rw [q1]; split <;> omega
  have hq : (UInt64.ofNat q).toNat = q := by rw [UInt64.toNat_ofNat']; omega
  have ad := added_of (n := n) (m := UInt64.ofNat q) (x := conv y) (c := c) (bs := (nats out).take o.toNat) g.ok.1 (by rw [cy, hq]; exact lt) (by rw [hq]; omega) (by omega)
  have nq : n + UInt64.ofNat q = n' := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, hq, nv]; omega)
  rw [hq, nq, cy] at ad
  have st := g.number (k := k) hv.2.2 hi e (by omega) (by omega) (by omega) ad yv.1 q1
  have sq := sp.number (k := k) (n := q) (x := y.toInt.toNat) (p := p.toInt) L5 (by rw [e] at nz; exact nz) hb ge (by split at hc <;> omega) (by omega) (by omega) (by omega) yv.1 q1
  have de : decide (y = 1) = decide (p.toInt = 0) := by rw [decide_eq_decide]; exact one
  refine ⟨⟨⟨?_, go, r1.2.1⟩, ?_⟩, ro, r1.2.1, by omega, by omega, by omega, by omega⟩
  · rw [s1, r1.1, de]; exact st
  · show Space _ (i + 1).toNat (8 * o.toNat + n'.toNat) r.toInt.toNat (decide (y = 1)).toNat 0
    rw [s1, r1.1, de, nv, ← Nat.add_assoc]
    by_cases z : p.toInt = 0
    · rw [decide_eq_true z]; rw [ite_eq_left z] at sq; exact sq
    · rw [decide_eq_false z]; rw [ite_eq_right z] at sq; exact sq
theorem pow16 : ∀ j : Fin 9, (Int16.ofNat (2 ^ (j.val + 1))).toInt = ((2 ^ (j.val + 1) : Nat) : Int) ∧ (Int16.ofNat (2 ^ (j.val + 1)) >>> 1).toInt = ((2 ^ j.val : Nat) : Int) := by decide +kernel
/-- The threshold is halved until it fits what is left. -/
theorem halve (pw : power t m) (h : r < t) (h1 : 1 ≤ r.toInt) : power (t >>> 1) (m - 1) ∧ r.toInt < 2 * (t >>> 1).toInt ∧ (t >>> 1).toInt.toNat < t.toInt.toNat := by
  obtain ⟨k, k9, tk, mk⟩ := pw
  have h := lt16.1 h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => simp at tk; omega
    | succ j => exact ⟨j, rfl⟩
  have f := pow16 ⟨j, by omega⟩
  dsimp only at f
  obtain rfl : t = Int16.ofNat (2 ^ (j + 1)) := Int16.toInt_inj.1 (tk.trans f.1.symm)
  have e := f.2
  have p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have pj := Nat.two_pow_pos j
  exact ⟨⟨j, by omega, e, by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 1 ≤ _; omega)), mk]; rfl⟩, by omega, by omega⟩
theorem room_of (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) (p : space d i most prev n o) (ro : roomy d out) (h16 : 16 < n) : o.toNat + 2 ≤ out.data.size := by
  obtain ⟨L5, w, -, len, -⟩ := hw.nums hv
  have := h.le
  rw [show out.data.size = _ from ro]; exact Space.room p L5 (n := d.symbolLen.toNat) (by omega) w (by omega) (UInt64.lt_iff_toNat_lt.1 h16)
theorem flush_of' (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) (p : space d i most prev n o) (ro : roomy d out) (h16 : 16 < n) (n32 : n.toNat ≤ 32)
    (s1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = (conv o : Int64).toInt.toNat then conv c else out.data[k]!)
    (s2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = (conv (o + 1) : Int64).toInt.toNat then conv (c >>> 8) else out1.data[k]!) :
    counting d i most prev (c >>> 16) (n - 16) out2 (o + 2) ∧ space d i most prev (n - 16) (o + 2) ∧ roomy d out2 ∧ 1 ≤ (n - 16).toNat ∧ (n - 16).toNat ≤ 16 := by
  have h' := UInt64.lt_iff_toNat_lt.1 h16
  change 16 < n.toNat at h'
  obtain ⟨t1, t2, t3⟩ := flush_two h s1 g1 s2 g2 (room_of hv hw h p ro h16) h'
  refine ⟨t1, ?_, ro.size (s2.trans s1), by omega, by omega⟩
  show Space _ _ (8 * (o + 2).toNat + (n - 16).toNat) _ _ _
  rw [t2, t3, show 8 * (o.toNat + 2) + (n.toNat - 16) = 8 * o.toNat + n.toNat by omega]; exact p
/-- After the last number, all codes are written. -/
theorem end_of (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) (p : space d i most prev n o) (ro : roomy d out) (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) (h1 : ¬ 1 < most) :
    i.toNat = d.symbolLen.toNat ∧ Counting d.actualTableLog.toNat (probs d) (probs d).length 1 false ⟨c.toNat, n.toNat, (nats out).take o.toNat⟩ ∧ o.toNat + 2 ≤ out.data.size ∧ out.data.size ≤ 12 := by
  obtain ⟨L5, w, -, len, -⟩ := hw.nums hv
  have q := mt lt16.2 h1
  have q' := h.2.2
  have m1 : most.toInt.toNat = 1 := by change ¬ 1 < _ at q; omega
  obtain ⟨g, -, -⟩ := h
  rw [m1] at g
  have hp : prev = false := by
    cases prev with
    | false => rfl
    | true => have := g.more rfl; omega
  subst hp
  have a : i.toNat = (probs d).length := g.all hv.2.2 hw.2.2
  have ro : out.data.size = _ := ro
  refine ⟨by omega, by rw [← a]; exact g, ?_, by rw [ro]; rcases L5 with h | h <;> rw [h] <;> omega⟩
  rw [ro]; change Space _ _ _ _ 0 0 at p; rw [show i.toNat = d.symbolLen.toNat by omega] at p; exact p.room_end L5 w (by omega)
theorem out_end (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) (h : o.toNat + 2 ≤ out.data.size) (h12 : out.data.size ≤ 12) :
    (conv (o + (n + 7) / 8) : Int64).toInt = ((o.toNat + (n.toNat + 7) / 8 : Nat) : Int) ∧ (n.toNat + 7) / 8 ≤ 2 := by
  have e : (o + (n + 7) / 8).toNat = o.toNat + (n.toNat + 7) / 8 := by
    rw [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_add]; show (_ + (_ + 7) % 2 ^ 64 / 8) % 2 ^ 64 = _; omega
  exact ⟨by rw [conv64_i (by omega), e], by omega⟩
theorem bytes_take {c k : Nat} (h : k ≤ 2) : (bytes c 2).take k = bytes c k := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals rfl
theorem tabled_of (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) (p : space d i most prev n o) (ro : roomy d out) (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) (h1 : ¬ 1 < most)
    (s1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = (conv o : Int64).toInt.toNat then conv c else out.data[k]!)
    (s2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = (conv (o + 1) : Int64).toInt.toNat then conv (c >>> 8) else out1.data[k]!)
    {a : Slice UInt8} (sa : (a.data.size : Int) = (conv (o + (n + 7) / 8) : Int64).toInt - (0 : Int64).toInt) (ga : ∀ k : Nat, k < a.data.size → a.data[k]! = out2.data[((0 : Int64)).toInt.toNat + k]!) :
    tabled { d with Out := a } a := by
  obtain ⟨-, g, r, r12⟩ := end_of hv hw h p ro n1 n2 h1
  obtain ⟨e, k2⟩ := out_end n1 n2 r r12
  have two := put_two s1 g1 s2 g2 r
  rw [e] at sa
  have sz : a.data.size = o.toNat + (n.toNat + 7) / 8 := by change _ = _ - (0 : Int) at sa; omega
  have na : nats a = (nats out).take o.toNat ++ bytes c.toNat ((n.toNat + 7) / 8) := by
    have : nats a = ((nats out2).take (o.toNat + 2)).take (o.toNat + (n.toNat + 7) / 8) := by
      refine List.ext_getElem (by simp; omega) fun k x y => ?_
      have hk : k < a.data.size := by simpa using x
      rw [List.getElem_take, List.getElem_take, get_list k a hk, ga k hk, get_list k out2 (by omega)]
      rw [show (0 : Int64).toInt.toNat + k = k from Nat.zero_add k]
    rw [this, two, List.take_append, List.take_of_length_le (by simp; omega), show o.toNat + (n.toNat + 7) / 8 - ((nats out).take o.toNat).length = (n.toNat + 7) / 8 by simp; omega, bytes_take k2]
  have dn := (g.done hv.2.2 na).1
  refine ⟨?_, by omega⟩
  have l : (nats a).length = a.data.size := by simp
  rw [l] at dn; exact dn
/-! ### Numbers of the conditions -/
theorem idx0 (h : o.toNat + 2 ≤ out.data.size) : (0 : Int) ≤ (conv o : Int64).toInt ∧ (conv o : Int64).toInt < out.data.size := by
  have := out.size_lt; rw [conv64_i (by omega)]; omega
theorem idx1 (h : o.toNat + 2 ≤ out.data.size) : (0 : Int) ≤ (conv (o + 1) : Int64).toInt ∧ (conv (o + 1) : Int64).toInt < out.data.size := by
  have := out.size_lt
  have o1 : (o + 1).toNat = o.toNat + 1 := by rw [UInt64.toNat_add]; show (o.toNat + 1) % 2 ^ 64 = _; omega
  rw [conv64_i (by omega), o1]; omega
theorem idx1' (e : out1.data.size = out.data.size) (h : o.toNat + 2 ≤ out.data.size) : (conv (o + 1) : Int64).toInt < out1.data.size := by rw [e]; exact (idx1 h).2
theorem mid.index (h : mid d i most c n out o) (hv : valid d) (hw : weights d) : (0 : Int) ≤ (conv i : Int64).toInt ∧ (conv i : Int64).toInt < d.norm.data.size := index_at hv hw h.2.2.2.2.1
theorem zeros.index (h1 : 1 < most) (z : zeros d i j) (h : counting d i most prev c n out o) (hv : valid d) (hw : weights d) : (0 : Int) ≤ (conv j : Int64).toInt ∧ (conv j : Int64).toInt < d.norm.data.size := index_at hv hw (z.lt hv hw h h1)
theorem zeros.less (h1 : 1 < most) (z : zeros d i j) (h : counting d i most prev c n out o) (hv : valid d) (hw : weights d) : (300 - ((j + 1).toNat : Int)).toNat < (300 - (j.toNat : Int)).toNat := by
  have := z.lt hv hw h h1; have := hw.1; rw [succ16 (by omega)]; omega
theorem three_less (hw : weights d) (z : zeros d i j) (h : i + 3 ≤ j) : (300 - ((i + 3).toNat : Int)).toNat < (300 - (i.toNat : Int)).toNat := by have := three_nums hw z h; omega
theorem three_sum (hw : weights d) (z : zeros d i j) (h : i + 3 ≤ j) (hn : (n.toNat : Int) + j.toNat ≤ i.toNat + 28) (n1 : 1 ≤ (n.toNat : Int)) :
    1 ≤ ((n + 2).toNat : Int) ∧ ((n + 2).toNat : Int) + j.toNat ≤ (i + 3).toNat + 28 := by
  have := three_nums hw z h; have := add2 (n := n) (by omega); omega
theorem owed_sum (hw : weights d) (z : zeros d i j) (n2 : (n.toNat : Int) ≤ 16) : (n.toNat : Int) + j.toNat ≤ i.toNat + 28 := by
  have := z.1; have := z.2.1; have := hw.1; omega
theorem next_less' (e : i = j) (z : zeros d i' j) (h : i.toNat < 12) : (300 - ((i + 1).toNat : Int)).toNat < (300 - (i'.toNat : Int)).toNat := by
  have := z.1; subst e; rw [succ16 (by omega)]; omega
theorem next_less1 (e : i = j) (h : i.toNat < 12) : (300 - ((i + 1).toNat : Int)).toNat < (300 - (j.toNat : Int)).toNat := by subst e; rw [succ16 (by omega)]; omega
theorem next_less (h : i.toNat < 12) : (300 - ((i + 1).toNat : Int)).toNat < (300 - (i.toNat : Int)).toNat := by rw [succ16 (by omega)]; omega
theorem same_refl : same d d := ⟨rfl, rfl, rfl⟩
theorem same_out {a : Slice UInt8} : same d { d with Out := a } := ⟨rfl, rfl, rfl⟩
theorem counted_out {a : Slice UInt8} : counted d { d with Out := a } := ⟨rfl, rfl⟩
theorem header_nums (hv : valid d) (hw : weights d) : (0 : Int) ≤ (((conv d.symbolLen : Int64) * conv d.actualTableLog + 4 + 2) >>> 3 + 3).toInt ∧ (((conv d.symbolLen : Int64) * conv d.actualTableLog + 4 + 2) >>> 3 + 3).toInt < 1099511627776 := by
  rw [header_int hv hw]
  obtain ⟨h | h, w, -⟩ := hw.nums hv <;> rw [h] <;> omega
theorem start_nums (hv : valid d) (hw : weights d) : (conv (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) : Int16).toInt ≤ (conv ((if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) + 1) : Int16).toInt ∧
    (conv ((if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) + 1) : Int16).toInt < 2 * (conv (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) : Int16).toInt := by
  obtain ⟨a, b⟩ := top_int hv hw
  rw [a, b]
  have : 32 ≤ 2 ^ d.actualTableLog.toNat := by rcases (hw.nums hv).1 with h | h <;> rw [h] <;> decide
  omega
theorem end_nums (hv : valid d) (hw : weights d) (h : counting d i most prev c n out o) (p : space d i most prev n o) (ro : roomy d out) (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) (h1 : ¬ 1 < most) :
    ¬ d.symbolLen < i ∧ o.toNat + 2 ≤ out.data.size ∧ (0 : Int64).toInt ≤ (conv (o + (n + 7) / 8) : Int64).toInt ∧ (conv (o + (n + 7) / 8) : Int64).toInt ≤ out.data.size := by
  obtain ⟨a, -, r, r12⟩ := end_of hv hw h p ro n1 n2 h1
  obtain ⟨e, k2⟩ := out_end n1 n2 r r12
  refine ⟨fun x => ?_, r, ?_, by rw [e]; omega⟩
  · have := UInt16.lt_iff_toNat_lt.1 x; omega
  · rw [e]; exact Int.natCast_nonneg _
theorem header_ge (hv : valid d) (hw : weights d) : (0 : Int) ≤ (((conv d.symbolLen : Int64) * conv d.actualTableLog + 4 + 2) >>> 3 + 3).toInt := (header_nums hv hw).1
theorem header_lt (hv : valid d) (hw : weights d) : (((conv d.symbolLen : Int64) * conv d.actualTableLog + 4 + 2) >>> 3 + 3).toInt < 1099511627776 := (header_nums hv hw).2
theorem small_nums (h : ¬ 16 < n) : n.toNat ≤ 16 := Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.2 x)
theorem idx0_ge (h : o.toNat + 2 ≤ out.data.size) : (0 : Int) ≤ (conv o : Int64).toInt := (idx0 h).1
theorem idx1_ge (h : o.toNat + 2 ≤ out.data.size) : (0 : Int) ≤ (conv (o + 1) : Int64).toInt := (idx1 h).1
theorem small_int (h : ¬ 16 < n) : (n.toNat : Int) ≤ 16 := by have := small_nums h; omega
theorem halve_lt (h : r < t) (pw : power t m) (h1 : (1 : Int) ≤ r.toInt) : r.toInt < (2 : Int) * (t >>> 1).toInt := (halve pw h h1).2.1
end fencgo
