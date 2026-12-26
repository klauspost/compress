import streamgo.streamgo_gen
import fencgo.lemmasb
import Bridge.NumInt
import Bridge.Slice
/-! What huff0's writers of streams need: the bits of `bitState`, and the buffer. Of its `bitWriter`, `fencgo/lemmasb.lean` says it already. -/
open Go2Lean Bridge Zstd.Written
namespace streamgo
open fencgo (nats)
/-- huff0's `bitWriter` as fse's, which is the same. -/
abbrev fse (b : bitWriter) : fencgo.bitWriter := ⟨b.bitContainer, b.nBits, b.out⟩
theorem nats_len (s : Slice UInt8) : (nats s).length = s.data.size := by simp
theorem and63 {n : UInt64} (h : n.toNat ≤ 63) : (n &&& 63).toNat = n.toNat := by
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
/-- Bits behind those that wait. -/
theorem or_shl {c x n : UInt64} {k m : Nat} (hn : (n &&& 63).toNat = k) (hc : c.toNat < 2 ^ k) (hx : x.toNat < 2 ^ m) (h : k + m ≤ 64) (h6 : k ≤ 63) :
    (c ||| if (n &&& 63).toNat < 64 then x <<< UInt64.ofNat (n &&& 63).toNat else 0).toNat = put c.toNat k x.toNat m := by
  have lt : x.toNat * 2 ^ k < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
    rw [← Nat.pow_add] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hn, ite_eq_left (by omega), UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show k < 64 by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt, fencgo.or_put hc, put_small hx]
theorem add_nat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]
theorem add_of {s : bitState} {v n : UInt64} (w : waits s) (h : (s.nb.toNat : Int) ≤ 7) (hn : (n.toNat : Int) ≤ 44) (hv : below v n) :
    let r : bitState := { c := s.c ||| if (s.nb &&& 63).toNat < 64 then v <<< UInt64.ofNat (s.nb &&& 63).toNat else 0, nb := s.nb + n, pos := s.pos }
    waits r ∧ joined s r v n := by
  intro r
  have e : r.c.toNat = put s.c.toNat s.nb.toNat v.toNat n.toNat := or_shl (and63 (by omega)) w hv (by omega) (by omega)
  have m : r.nb.toNat = s.nb.toNat + n.toNat := add_nat (by omega)
  exact ⟨by show r.c.toNat < 2 ^ r.nb.toNat; rw [e, m]; exact put_lt w, rfl, m, e⟩
theorem four_of {a b c d : cTableEntry} (ha : small a) (hb : small b) (hc : small c) (hd : small d) :
    let n1 : UInt64 := conv a.nBits; let n2 := n1 + conv b.nBits; let n3 := n2 + conv c.nBits; let n4 := n3 + conv d.nBits
    let v : UInt64 := ((conv a.val ||| if (n1 &&& 63).toNat < 64 then conv b.val <<< UInt64.ofNat (n1 &&& 63).toNat else 0) |||
      if (n2 &&& 63).toNat < 64 then conv c.val <<< UInt64.ofNat (n2 &&& 63).toNat else 0) ||| if (n3 &&& 63).toNat < 64 then conv d.val <<< UInt64.ofNat (n3 &&& 63).toNat else 0
    (n4.toNat : Int) ≤ 44 ∧ below v n4 ∧ four a b c d v n4 := by
  intro n1 n2 n3 n4 v
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; obtain ⟨c1, c2⟩ := hc; obtain ⟨d1, d2⟩ := hd
  have e1 : n1.toNat = a.nBits.toNat := conv8_64 _
  have e2 : n2.toNat = a.nBits.toNat + b.nBits.toNat := by rw [← e1, ← conv8_64 b.nBits]; exact add_nat (by rw [e1, conv8_64]; omega)
  have e3 : n3.toNat = a.nBits.toNat + b.nBits.toNat + c.nBits.toNat := by rw [← e2, ← conv8_64 c.nBits]; exact add_nat (by rw [e2, conv8_64]; omega)
  have e4 : n4.toNat = a.nBits.toNat + b.nBits.toNat + c.nBits.toNat + d.nBits.toNat := by rw [← e3, ← conv8_64 d.nBits]; exact add_nat (by rw [e3, conv8_64]; omega)
  have v1 := or_shl (c := conv a.val) (x := conv b.val) (n := n1) (m := b.nBits.toNat) (by rw [and63 (by omega), e1]) (by rw [fencgo.conv16_64]; exact a2) (by rw [fencgo.conv16_64]; exact b2) (by omega) (by omega)
  rw [fencgo.conv16_64, fencgo.conv16_64] at v1
  have l1 := put_lt (v := b.val.toNat) (n := b.nBits.toNat) a2
  have v2 := or_shl (c := conv a.val ||| if (n1 &&& 63).toNat < 64 then conv b.val <<< UInt64.ofNat (n1 &&& 63).toNat else 0) (x := conv c.val) (n := n2) (m := c.nBits.toNat)
    (by rw [and63 (by omega), e2]) (by rw [v1]; exact l1) (by rw [fencgo.conv16_64]; exact c2) (by omega) (by omega)
  rw [v1, fencgo.conv16_64] at v2
  have l2 := put_lt (v := c.val.toNat) (n := c.nBits.toNat) l1
  have v3 := or_shl (c := (conv a.val ||| if (n1 &&& 63).toNat < 64 then conv b.val <<< UInt64.ofNat (n1 &&& 63).toNat else 0) ||| if (n2 &&& 63).toNat < 64 then conv c.val <<< UInt64.ofNat (n2 &&& 63).toNat else 0)
    (x := conv d.val) (n := n3) (m := d.nBits.toNat) (by rw [and63 (by omega), e3]) (by rw [v2]; exact l2) (by rw [fencgo.conv16_64]; exact d2) (by omega) (by omega)
  rw [v2, fencgo.conv16_64] at v3
  exact ⟨by omega, by show v.toNat < 2 ^ n4.toNat; rw [show v.toNat = _ from v3, e4]; exact put_lt l2, e4, v3⟩
theorem sym_of {b : bitWriter} {e : cTableEntry} (cl : clean b) (h : (b.nBits.toNat : Int) ≤ 22) (s : small e) :
    let c := b.bitContainer ||| if (b.nBits &&& 63).toNat < 64 then conv e.val <<< UInt64.ofNat (b.nBits &&& 63).toNat else 0
    clean { bitContainer := c, nBits := b.nBits + e.nBits, out := b.out } ∧ added b { bitContainer := c, nBits := b.nBits + e.nBits, out := b.out } e.val e.nBits :=
  fencgo.add_of (b := fse b) cl (by have := s.1; show (b.nBits.toNat : Int) + _ ≤ 64; omega) (by rw [fencgo.conv16_64, Nat.mod_eq_of_lt s.2])
theorem flush_nums : ∀ n : Fin 64, (UInt64.ofNat n.val &&& ~~~7 &&& 63).toNat = 8 * (n.val / 8) ∧ (UInt64.ofNat n.val &&& 7).toNat = n.val % 8 ∧ (UInt64.ofNat n.val >>> 3).toNat = n.val / 8 := by decide +kernel
theorem take_bytes : ∀ (k m c : Nat), k ≤ m → (bytes c m).take k = bytes c k
  | 0, _, _, _ => by simp [bytes]
  | k + 1, m + 1, c, h => by rw [bytes, bytes, List.take_succ_cons, take_bytes k m _ (by omega)]
theorem flush_of {s : bitState} {b r : Slice UInt8} (w : waits s) (h : (s.nb.toNat : Int) ≤ 63) (h0 : 0 ≤ s.pos.toInt) (h1 : s.pos.toInt ≤ (b.data.size : Int) - 8) (h2 : (b.data.size : Int) < 1125899906842624) (t : stored b r s.pos s.c) :
    let q : bitState := { c := if (s.nb &&& ~~~7 &&& 63).toNat < 64 then s.c >>> UInt64.ofNat (s.nb &&& ~~~7 &&& 63).toNat else 0, nb := s.nb &&& 7, pos := s.pos + conv (s.nb >>> 3) }
    waits q ∧ (q.nb.toNat : Int) ≤ 7 ∧ (r.data.size : Int) = b.data.size ∧ flushed b r s q := by
  intro q
  obtain ⟨m1, m2, m3⟩ := flush_nums ⟨s.nb.toNat, by omega⟩
  simp only [UInt64.ofNat_toNat] at m1 m2 m3
  have ec : q.c.toNat = s.c.toNat / 2 ^ (8 * (s.nb.toNat / 8)) := by
    show (if _ then _ else _ : UInt64).toNat = _
    rw [m1, ite_eq_left (by omega)]; exact shr _ _ (by omega)
  have ep : q.pos.toInt = s.pos.toInt + s.nb.toNat / 8 := by
    have c : (conv (s.nb >>> 3) : Int64).toInt = (s.nb.toNat / 8 : Nat) := by rw [conv64_i (by omega), m3]
    show (s.pos + conv (s.nb >>> 3)).toInt = _
    rw [add_ok (by rw [c]; omega), c]; omega
  have t : nats r = (nats b).take s.pos.toInt.toNat ++ bytes s.c.toNat 8 ++ (nats b).drop (s.pos.toInt.toNat + 8) := t
  have lb : (nats b).length = b.data.size := by simp
  have lr : (nats r).length = b.data.size := by rw [t]; simp only [List.length_append, List.length_take, List.length_drop, bytes_length, lb]; omega
  have lt : ((nats b).take s.pos.toInt.toNat).length = s.pos.toInt.toNat := by rw [List.length_take]; omega
  refine ⟨?_, by show ((s.nb &&& 7).toNat : Int) ≤ 7; rw [m2]; omega, by have := nats_len r; omega, ep, m2, ec, ?_⟩
  · show q.c.toNat < 2 ^ (s.nb &&& 7).toNat
    rw [ec, m2, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show s.nb.toNat % 8 + 8 * (s.nb.toNat / 8) = s.nb.toNat by omega]; exact w
  · show (nats r).take q.pos.toInt.toNat = (nats b).take s.pos.toInt.toNat ++ bytes s.c.toNat (s.nb.toNat / 8)
    rw [t, ep, List.append_assoc, List.take_append, lt, List.take_of_length_le (by rw [lt]; omega), show (s.pos.toInt + (s.nb.toNat : Int) / 8).toNat - s.pos.toInt.toNat = s.nb.toNat / 8 by omega,
      List.take_append_of_le_length (by rw [bytes_length]; omega), take_bytes _ _ _ (by omega)]
theorem full_of {c a r : Slice cTableEntry} (h : (c.data.size : Int) ≤ 256) (ha : (a.data.size : Int) = (256 - c.len).toInt) (hr : r.data.size = c.data.size + a.data.size)
    (e : ∀ k : Nat, r.data[k]! = if k < c.data.size then c.data[k]! else a.data[k - c.data.size]!) : begins c r := by
  have l : (256 - c.len).toInt = 256 - c.data.size := by rw [sub_ok (by rw [len_int]; show _ ≤ (256 : Int) ∧ (256 : Int) < _ ∧ _; omega), len_int]; rfl
  exact ⟨by omega, fun j hj => by rw [e, ite_eq_left hj]⟩
theorem full_room {c : Slice cTableEntry} (h : (c.data.size : Int) ≤ 256) : (256 - c.len).toInt = 256 - c.data.size := by
  rw [sub_ok (by rw [len_int]; show _ ≤ (256 : Int) ∧ (256 : Int) < _ ∧ _; omega), len_int]; rfl
theorem grow_of {o a b r : Slice UInt8} {p : Int64} (h0 : 0 ≤ p.toInt) (h : p.toInt ≤ (o.data.size : Int)) (ha : (a.data.size : Int) = p.toInt - Int64.toInt 0)
    (ea : ∀ k : Nat, k < a.data.size → a.data[k]! = o.data[(Int64.toInt 0).toNat + k]!) (hr : r.data.size = a.data.size + b.data.size) (e : ∀ k : Nat, r.data[k]! = if k < a.data.size then a.data[k]! else b.data[k - a.data.size]!) : keeps o r p := by
  have z : Int64.toInt 0 = 0 := rfl
  rw [z] at ha ea
  show (nats r).take p.toInt.toNat = (nats o).take p.toInt.toNat
  refine List.ext_getElem (by rw [List.length_take, List.length_take, nats_len, nats_len]; omega) fun i h1 h2 => ?_
  rw [List.length_take, nats_len] at h1
  have hi : i < a.data.size := by omega
  have := (e i).trans ((ite_eq_left hi).trans (ea i hi))
  rw [getElem!_pos r.data i (by omega), getElem!_pos o.data _ (by simp; omega)] at this
  simp [this]
end streamgo
