import fencgo.fencgo_gen
import Bridge.Num
/-! What fse's `bitWriter` needs. -/
open Go2Lean Bridge Zstd.Written
namespace fencgo
abbrev nats (s : Slice UInt8) : List Nat := s.data.toList.map (·.toNat)
abbrev bits (b : bitWriter) : Bits := ⟨b.bitContainer.toNat, b.nBits.toNat, nats b.out⟩
/-- The lowest byte of a length, and what is left without it. -/
theorem low_byte {x : Int64} (h : 0 ≤ x.toInt) : (conv x : UInt8).toNat = x.toInt.toNat % 256 := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem high_int (x : Int64) : (x >>> 8).toInt = x.toInt / 256 := by
  show (x.toBitVec.sshiftRight' ((8 : Int64).toBitVec.smod 64)).toInt = _
  rw [BitVec.toInt_sshiftRight']; exact Int.shiftRight_eq_div_pow ..
theorem push_nats {a b : Slice UInt8} {x : UInt8} (h : b.data.size = a.data.size + 1) (e : ∀ k : Nat, b.data[k]! = if k = a.data.size then x else a.data[k]!) : nats b = nats a ++ [x.toNat] := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < b.data.size := by simpa using h1
  have q := e i
  rw [getElem!_pos b.data i hi] at q
  rw [List.getElem_map, Array.getElem_toList, q]
  by_cases c : i = a.data.size
  · subst c; simp
  · have hj : i < a.data.size := by omega
    rw [ite_eq_right c, getElem!_pos a.data i hj, List.getElem_append_left (by simpa using hj), List.getElem_map, Array.getElem_toList]
theorem append_nats {out a b : Slice UInt8} (hs : out.data.size = a.data.size + b.data.size) (e : ∀ k : Nat, out.data[k]! = if k < a.data.size then a.data[k]! else b.data[k - a.data.size]!) : nats out = nats a ++ nats b := by
  apply List.ext_getElem
  · simp [hs]
  intro k h1 h2
  have h1 : k < out.data.size := by simpa using h1
  have := e k
  rw [getElem!_pos out.data k h1] at this
  simp only [List.getElem_append, List.getElem_map, List.length_map, Array.length_toList, Array.getElem_toList, this]
  split
  · rename_i x; rw [getElem!_pos a.data k x]
  · rename_i x; rw [getElem!_pos b.data _ (by omega)]
theorem conv64_8 (x : UInt64) : (conv x : UInt8).toNat = x.toNat % 256 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; omega
theorem byte_at (c n : UInt64) (h : n.toNat < 64) : (conv (c >>> n) : UInt8).toNat = c.toNat / 2 ^ n.toNat % 256 := by
  have e : (c >>> n).toNat = c.toNat / 2 ^ n.toNat := by rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h]; exact Nat.shiftRight_eq_div_pow ..
  rw [← e]; exact conv64_8 _
/-- The first `k` of the bytes that wait are in `a`. -/
def Grown (b : bitWriter) (a : Slice UInt8) (k : Nat) : Prop := nats a = nats b.out ++ bytes b.bitContainer.toNat k ∧ a.data.size = b.out.data.size + k
theorem grown_zero {b : bitWriter} : Grown b b.out 0 := ⟨by simp [bytes], rfl⟩
theorem Grown.next {b : bitWriter} {a a' : Slice UInt8} {k : Nat} {x : UInt8} (g : Grown b a k) (hx : x.toNat = b.bitContainer.toNat / 2 ^ (8 * k) % 256)
    (h : a'.data.size = a.data.size + 1) (e : ∀ k : Nat, a'.data[k]! = if k = a.data.size then x else a.data[k]!) : Grown b a' (k + 1) :=
  ⟨by rw [push_nats h e, g.1, hx, bytes_snoc, List.append_assoc], by rw [h, g.2]; rfl⟩
theorem Grown.first {b : bitWriter} {a' : Slice UInt8} (h : a'.data.size = b.out.data.size + 1) (e : ∀ k : Nat, a'.data[k]! = if k = b.out.data.size then conv b.bitContainer else b.out.data[k]!) : Grown b a' 1 :=
  grown_zero.next (by rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; exact conv64_8 _) h e
theorem Grown.more {b : bitWriter} {a a' : Slice UInt8} {k : Nat} {n : UInt64} (g : Grown b a k) (h : a'.data.size = a.data.size + 1)
    (e : ∀ k : Nat, a'.data[k]! = if k = a.data.size then conv (b.bitContainer >>> n) else a.data[k]!) (hn : n.toNat = 8 * k) (h8 : k < 8) : Grown b a' (k + 1) :=
  g.next (by rw [byte_at _ _ (by omega), hn]) h e
theorem Grown.room {b : bitWriter} {a : Slice UInt8} {k : Nat} (g : Grown b a k) (h : (b.out.data.size : Int) < 1099511627776) (h8 : k ≤ 8) : a.data.size + 1 < 9223372036854775808 := by
  have := g.2; omega
theorem Grown.moved {b : bitWriter} {a : Slice UInt8} {k : Nat} {m : UInt8} {c : UInt64} (g : Grown b a k) (hk : 8 * k ≤ b.nBits.toNat) (hm : m.toNat = b.nBits.toNat - 8 * k)
    (hc : c.toNat = b.bitContainer.toNat / 2 ^ (8 * k)) (cl : clean b) : clean { bitContainer := c, nBits := m, out := a } ∧ moved b { bitContainer := c, nBits := m, out := a } := by
  have q : (bits b).Moved ⟨c.toNat, m.toNat, nats a⟩ := Bits.moved_of hk g.1 hm hc
  refine ⟨⟨by have := cl.1; show m.toNat ≤ 64; omega, ?_⟩, q⟩
  show c.toNat < 2 ^ m.toNat
  have := cl.2
  rw [hc, hm, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hk]; exact this
theorem moved_self {b : bitWriter} : moved b b := ⟨[], by simp, by simp, by simp, by simp [Zstd.Huff.stream]⟩
theorem or_put {c x m : Nat} (h : c < 2 ^ m) : c ||| x * 2 ^ m = c + x * 2 ^ m := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem mask_at {n : UInt8} (h : (n.toNat : Int) ≤ 16) : (bitMask16.data[(conv (n &&& 31) : Int64).toInt.toNat]!).toNat = 2 ^ n.toNat - 1 ∧ 0 ≤ (conv (n &&& 31) : Int64).toInt ∧ (conv (n &&& 31) : Int64).toInt < bitMask16.data.size := by
  have k : ∀ n : Fin 17, (bitMask16.data[(conv (UInt8.ofNat n.val &&& 31) : Int64).toInt.toNat]!).toNat = 2 ^ n.val - 1 ∧ 0 ≤ (conv (UInt8.ofNat n.val &&& 31) : Int64).toInt ∧
    (conv (UInt8.ofNat n.val &&& 31) : Int64).toInt < bitMask16.data.size := by decide +kernel
  have := k ⟨n.toNat, by omega⟩
  simpa using this
theorem and63 (x : UInt8) (h : x.toNat ≤ 63) : (x &&& 63).toNat = x.toNat := by
  rw [UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
/-- Bits behind those that wait. -/
theorem add_num {b : bitWriter} {v : Nat} {n : UInt8} {x : UInt64} (cl : clean b) (h : (b.nBits.toNat : Int) + n.toNat ≤ 64) (hx : x.toNat = v % 2 ^ n.toNat) :
    let c := b.bitContainer ||| if (b.nBits &&& 63).toNat < 64 then x <<< UInt64.ofNat (b.nBits &&& 63).toNat else 0
    clean { bitContainer := c, nBits := b.nBits + n, out := b.out } ∧ (bits b).Added (bits { bitContainer := c, nBits := b.nBits + n, out := b.out }) v n.toNat := by
  intro c
  have hn : (b.nBits + n).toNat = b.nBits.toNat + n.toNat := by rw [UInt8.toNat_add]; omega
  have e : c.toNat = put b.bitContainer.toNat b.nBits.toNat v n.toNat := by
    show (b.bitContainer ||| _).toNat = _
    unfold put
    by_cases q : b.nBits.toNat ≤ 63
    · have lt : x.toNat * 2 ^ b.nBits.toNat < 2 ^ 64 := by
        have a := Nat.mod_lt v (Nat.two_pow_pos n.toNat)
        rw [← hx] at a
        have := Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos b.nBits.toNat)
        rw [← Nat.pow_add] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
      rw [and63 _ q, ite_eq_left (by omega), UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show b.nBits.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.nBits.toNat < 64 by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt, or_put cl.2, hx]
    · have n0 : n.toNat = 0 := by omega
      have x0 : x = 0 := UInt64.toNat_inj.1 (by rw [hx, n0, Nat.pow_zero, Nat.mod_one]; rfl)
      rw [x0, n0, Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.add_zero]
      split <;> simp
  exact ⟨⟨by show (b.nBits + n).toNat ≤ 64; omega, by show c.toNat < 2 ^ (b.nBits + n).toNat; rw [e, hn]; exact put_lt cl.2⟩, rfl, hn, e⟩
theorem add_of {b : bitWriter} {v : UInt16} {n : UInt8} {x : UInt64} (cl : clean b) (h : (b.nBits.toNat : Int) + n.toNat ≤ 64) (hx : x.toNat = v.toNat % 2 ^ n.toNat) :
    let c := b.bitContainer ||| if (b.nBits &&& 63).toNat < 64 then x <<< UInt64.ofNat (b.nBits &&& 63).toNat else 0
    clean { bitContainer := c, nBits := b.nBits + n, out := b.out } ∧ added b { bitContainer := c, nBits := b.nBits + n, out := b.out } v n := add_num cl h hx
theorem mask_val {v : UInt16} {n : UInt8} (h : (n.toNat : Int) ≤ 16) : (conv (v &&& bitMask16.data[(conv (n &&& 31) : Int64).toInt.toNat]!) : UInt64).toNat = v.toNat % 2 ^ n.toNat := by
  rw [conv16_64, UInt16.toNat_and, (mask_at h).1, Nat.and_two_pow_sub_one_eq_mod]
theorem cut_val {v : UInt16} {n : UInt8} (h : (n.toNat : Int) ≤ 16) (h0 : ¬ n = 0) : (conv (if (16 - n &&& 15).toNat < 16 then (if (16 - n &&& 15).toNat < 16 then v <<< UInt16.ofNat (16 - n &&& 15).toNat else 0) >>>
    UInt16.ofNat (16 - n &&& 15).toNat else 0) : UInt64).toNat = v.toNat % 2 ^ n.toNat := by
  have n0 : n.toNat ≠ 0 := fun q => h0 (UInt8.toNat_inj.1 q)
  have e : (16 - n &&& 15).toNat = 16 - n.toNat := by
    rw [UInt8.toNat_and, show (15 : UInt8).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show n.toNat ≤ 16; omega))]
    show (16 - n.toNat) % 2 ^ 4 = _; omega
  rw [e, ite_eq_left (by omega), ite_eq_left (by omega), conv16_64, UInt16.toNat_shiftRight, UInt16.toNat_shiftLeft, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show 16 - n.toNat < 2 ^ 16 by omega),
    Nat.mod_eq_of_lt (show 16 - n.toNat < 16 by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have p : 2 ^ 16 = 2 ^ n.toNat * 2 ^ (16 - n.toNat) := by rw [← Nat.pow_add]; congr 1; omega
  rw [p, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
theorem one_val {v : UInt16} {n : UInt8} (h : (n.toNat : Int) = 1) (h1 : (v.toNat : Int) = 1) : (conv v : UInt64).toNat = v.toNat % 2 ^ n.toNat := by
  rw [conv16_64, show n.toNat = 1 by omega, show v.toNat = 1 by omega]
theorem zero_add {b : bitWriter} {v : UInt16} : added b b v 0 := ⟨rfl, rfl, by show _ = put _ _ _ 0; simp [put, Nat.mod_one]⟩
theorem flush32_of {b : bitWriter} {a : Slice UInt8} (g : Grown b a 4) (h : ¬ b.nBits < 32) (h' : (b.nBits.toNat : Int) ≤ 63) (cl : clean b) :
    let c : bitWriter := { bitContainer := b.bitContainer >>> 32, nBits := b.nBits - 32, out := a }
    clean c ∧ (c.nBits.toNat : Int) ≤ 31 ∧ moved b c := by
  have h := UInt8.not_lt.1 h
  have hm : (b.nBits - 32).toNat = b.nBits.toNat - 32 := UInt8.toNat_sub_of_le _ _ h
  have h := UInt8.le_iff_toNat_le.1 h
  change 32 ≤ b.nBits.toNat at h
  have q := g.moved (m := b.nBits - 32) (c := b.bitContainer >>> 32) (by omega) (by omega) (by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..) cl
  exact ⟨q.1, by show ((b.nBits - 32).toNat : Int) ≤ 31; omega, q.2⟩
theorem flush_of {b : bitWriter} {a : Slice UInt8} {k : UInt8} (e : b.nBits >>> 3 = k) (g : Grown b a k.toNat) (cl : clean b) :
    let c : bitWriter := { bitContainer := if (b.nBits >>> 3 <<< 3).toNat < 64 then b.bitContainer >>> UInt64.ofNat (b.nBits >>> 3 <<< 3).toNat else 0, nBits := b.nBits &&& 7, out := a }
    clean c ∧ (c.nBits.toNat : Int) ≤ 7 ∧ moved b c := by
  have h := cl.1
  have ek : k.toNat = b.nBits.toNat / 8 := by rw [← e, UInt8.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  have es : (b.nBits >>> 3 <<< 3).toNat = 8 * k.toNat := by
    rw [e, UInt8.toNat_shiftLeft, Nat.shiftLeft_eq]; show k.toNat * 8 % 256 = _; omega
  have hm : (b.nBits &&& 7).toNat = b.nBits.toNat - 8 * k.toNat := by
    rw [UInt8.toNat_and, show (7 : UInt8).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hc : (if (b.nBits >>> 3 <<< 3).toNat < 64 then b.bitContainer >>> UInt64.ofNat (b.nBits >>> 3 <<< 3).toNat else 0).toNat = b.bitContainer.toNat / 2 ^ (8 * k.toNat) := by
    rw [es]
    by_cases q : 8 * k.toNat < 64
    · rw [ite_eq_left q]; exact shr _ _ q
    · rw [ite_eq_right q, show 8 * k.toNat = 64 by omega, Nat.div_eq_of_lt b.bitContainer.toNat_lt]; rfl
  have q := g.moved (by omega) hm hc cl
  exact ⟨q.1, by show ((b.nBits &&& 7).toNat : Int) ≤ 7; omega, q.2⟩
theorem flush_over {b : bitWriter} (cl : clean b) (h0 : ¬ b.nBits >>> 3 = 0) (h1 : ¬ b.nBits >>> 3 = 1) (h2 : ¬ b.nBits >>> 3 = 2) (h3 : ¬ b.nBits >>> 3 = 3) (h4 : ¬ b.nBits >>> 3 = 4)
    (h5 : ¬ b.nBits >>> 3 = 5) (h6 : ¬ b.nBits >>> 3 = 6) (h7 : ¬ b.nBits >>> 3 = 7) (h8 : ¬ b.nBits >>> 3 = 8) : False := by
  have h := cl.1
  have ek : (b.nBits >>> 3).toNat = b.nBits.toNat / 8 := by rw [UInt8.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  simp only [← UInt8.toNat_inj, ek, UInt8.reduceToNat] at *
  omega
theorem less32 {n : UInt8} (h : ¬ n < 32) (h' : (n.toNat : Int) ≤ 63) : ((n - 32).toNat : Int) ≤ 31 := by
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.not_lt.1 h)]; show ((n.toNat - 32 : Nat) : Int) ≤ 31; omega
theorem and7_le (n : UInt8) : ((n &&& 7).toNat : Int) ≤ 7 := by
  rw [UInt8.toNat_and]; exact Int.ofNat_le.2 Nat.and_le_right
theorem last_byte (n : UInt8) (h : n.toNat ≤ 64) : ((n + 7) >>> 3).toNat = (n.toNat + 7) / 8 := by
  rw [UInt8.toNat_shiftRight, UInt8.toNat_add]
  show ((n.toNat + 7) % 2 ^ 8) >>> 3 = _
  rw [Nat.shiftRight_eq_div_pow]; omega
theorem aligning_zero {b : bitWriter} : aligning b b.out 0 := (grown_zero (b := b)).1
theorem aligning_next {b : bitWriter} {a a' : Slice UInt8} {i : UInt8} {c : UInt64} (cl : clean b) (hi : i < (b.nBits + 7) >>> 3) (g : aligning b a i) (hc : (c.toNat : Int) = b.bitContainer.toNat)
    (h : a'.data.size = a.data.size + 1) (e : ∀ k : Nat, a'.data[k]! = if k = a.data.size then conv (if (i * 8).toNat < 64 then c >>> UInt64.ofNat (i * 8).toNat else 0) else a.data[k]!) : aligning b a' (i + 1) := by
  have lt := UInt8.lt_iff_toNat_lt.1 hi
  rw [last_byte _ cl.1] at lt
  have h64 := cl.1
  have n1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt8.toNat_add]; show (i.toNat + 1) % 256 = _; omega
  have n8 : (i * 8).toNat = 8 * i.toNat := by rw [UInt8.toNat_mul]; show (i.toNat * 8) % 256 = _; omega
  have hc : c = b.bitContainer := UInt64.toNat_inj.1 (Int.ofNat.inj hc)
  show nats a' = nats b.out ++ bytes _ (i + 1).toNat
  rw [push_nats h e, (show nats a = _ from g), n1, bytes_snoc, List.append_assoc, n8, ite_eq_left (by omega), hc, conv64_8, shr _ _ (by omega)]
theorem aligning_all {b : bitWriter} {a : Slice UInt8} {i : UInt8} (cl : clean b) (g : aligning b a i) (h : ¬ i < (b.nBits + 7) >>> 3) (h' : (i.toNat : Int) ≤ ((b.nBits + 7) >>> 3).toNat) : all b a := by
  have h := UInt8.le_iff_toNat_le.1 (UInt8.not_lt.1 h)
  have e : i.toNat = (b.nBits.toNat + 7) / 8 := by rw [last_byte _ cl.1] at h h'; omega
  show nats a = _; rw [← e]; exact g
theorem aligning_room {b : bitWriter} {a : Slice UInt8} {i : UInt8} (cl : clean b) (g : aligning b a i) (h : i < (b.nBits + 7) >>> 3) (hb : (b.out.data.size : Int) < 1099511627776) : a.data.size + 1 < 9223372036854775808 := by
  have h := UInt8.lt_iff_toNat_lt.1 h
  rw [last_byte _ cl.1] at h
  have := congrArg List.length (show nats a = nats b.out ++ bytes _ i.toNat from g)
  rw [List.length_append, bytes_length] at this; simp at this
  have := cl.1; omega
theorem next_nat {i n : UInt8} (h : i < n) : ((i + 1).toNat : Int) = i.toNat + 1 := by
  have := UInt8.lt_iff_toNat_lt.1 h
  have := n.toNat_lt
  rw [UInt8.toNat_add]; show (((i.toNat + 1) % 256 : Nat) : Int) = _; omega
theorem closed_of {b c : bitWriter} {o : Slice UInt8} (h : added b c 1 1) (a : all c o) : closed b o := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : nats c.out = nats b.out := h1
  have h2 : c.nBits.toNat = b.nBits.toNat + 1 := h2
  have h3 : c.bitContainer.toNat = put b.bitContainer.toNat b.nBits.toNat 1 1 := h3
  have a : nats o = nats c.out ++ bytes c.bitContainer.toNat ((c.nBits.toNat + 7) / 8) := a
  rw [h1, h2, h3] at a; exact a
theorem added_out {b c : bitWriter} {v : UInt16} {n : UInt8} (h : added b c v n) : c.out.data.size = b.out.data.size := by
  have := congrArg List.length (show nats c.out = nats b.out from h.1); simpa using this
end fencgo
