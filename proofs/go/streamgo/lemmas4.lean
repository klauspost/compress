import streamgo.lemmasx
/-! What huff0's `compress4X` needs. -/
open Go2Lean Bridge Zstd.Written
namespace streamgo
open fencgo (nats)
variable {src r r' t o o1 o2 a1 a2 a3 a4 a5 a6 : Slice UInt8} {i : Int64} {s v : Scratch}
theorem incompressible : ¬ ErrIncompressible = none := nofun
theorem table_self : sameTable s s := ⟨rfl, rfl⟩
theorem table_out (h : sameTable s v) : sameTable s { actualTableLog := v.actualTableLog, cTable := v.cTable, Out := o } := h
/-- The next stream, and how long the output can get with `k` bytes for each. -/
theorem next_four {k : Int} (h0 : 0 ≤ i.toInt) (h4 : i < 4) (hk : 3 ≤ k) : i.toInt < 4 ∧ (i + 1).toInt = i.toInt + 1 ∧ (i + 1).toInt * (2 * k + 16) = i.toInt * (2 * k + 16) + (2 * k + 16) ∧ i.toInt * (2 * k + 16) ≤ 4 * (2 * k + 16) := by
  have h4 : i.toInt < 4 := Int64.lt_iff_toInt_lt.1 h4
  have n := next_int h0 (by omega)
  exact ⟨h4, n, by rw [n, Int.add_mul, Int.one_mul], Int.mul_le_mul_of_nonneg_right (by omega) (by omega)⟩
/-- How many bytes a stream is for. -/
theorem seg (h : ¬ src.len < 12) (hs : (src.data.size : Int) < 1073741824) : ((src.len + 3) / 4).toInt = ((src.data.size : Int) + 3) / 4 ∧ 12 ≤ (src.data.size : Int) := by
  have l := len_int src
  have z : Int64.toInt 12 = 12 := rfl
  have f : Int64.toInt 4 = 4 := rfl
  have g : Int64.toInt 3 = 3 := rfl
  have h : 12 ≤ src.len.toInt := by have := mt Int64.lt_iff_toInt_lt.2 h; omega
  have a : (src.len + 3).toInt = src.data.size + 3 := by rw [add_ok (by omega), l, g]
  exact ⟨by rw [div_int (by omega) (by omega) (by omega), a, f, Int.tdiv_eq_ediv_of_nonneg (by omega)], by omega⟩
theorem coded_same (h : sameTable s v) (c : coded s) : coded v := by unfold streamgo.coded at *; rw [h.1, h.2]; exact c
theorem log_same (h : sameTable s v) (l : (s.actualTableLog.toNat : Int) ≤ 11) : (v.actualTableLog.toNat : Int) ≤ 11 := by rw [h.2]; exact l
theorem known_rest {d out : Slice UInt8} {N : Int64} (h : sameTable s v) (k : known s src) (q : quarters v d src r out N i) : known v r := by
  have k : Known (lens s) (nats src) := k
  have q : nats r = (nats src).drop _ := q.1
  show Known (lens v) (nats r)
  rw [q, show lens v = lens s by unfold lens; rw [h.1]]
  exact fun b hb => k b (List.mem_of_mem_drop hb)
theorem known_part {p : Prop} {k : Nat} (h : known v r) (e : nats t = (nats r).take k ∧ p) : known v t := by
  show Known _ (nats t); rw [e.1]; exact fun b hb => h b (List.mem_of_mem_take hb)
/-- `toDo` and what is left, if the input goes on behind them. -/
theorem split_more {N : Int64} (h : N < r.len) (hN : 3 ≤ N.toInt) (ts : (t.data.size : Int) = N.toInt - Int64.toInt 0) (te : ∀ k : Nat, k < t.data.size → t.data[k]! = r.data[(Int64.toInt 0).toNat + k]!)
    (rs : (r'.data.size : Int) = Int64.toInt r.len - Int64.toInt t.len) (re : ∀ k : Nat, k < r'.data.size → r'.data[k]! = r.data[(Int64.toInt t.len).toNat + k]!) :
    nats t = (nats r).take N.toInt.toNat ∧ nats r' = (nats r).drop N.toInt.toNat := by
  have z : Int64.toInt 0 = 0 := rfl
  have h := Int64.lt_iff_toInt_lt.1 h
  rw [len_int] at h rs
  rw [len_int] at rs re
  have a := nb_part (a := t) (src := r) (s := 0) (e := N.toInt.toNat) (by omega) (by omega) te
  have b := nb_part (a := r') (src := r) (s := N.toInt.toNat) (e := r.data.size) (by omega) (Nat.le_refl _) (by rw [show N.toInt.toNat = Int.toNat t.data.size by omega]; exact re)
  rw [List.drop_zero, Nat.sub_zero] at a
  rw [List.take_of_length_le (by rw [List.length_drop, nb_len]; omega)] at b
  exact ⟨a, b⟩
/-- If they are the last. -/
theorem split_last {N : Int64} (h : ¬ N < r.len) (hN : 3 ≤ N.toInt) (rs : (r'.data.size : Int) = Int64.toInt r.len - Int64.toInt r.len) :
    (nats r = (nats r).take N.toInt.toNat ∧ nats r' = (nats r).drop N.toInt.toNat) ∧ (r.data.size : Int) ≤ N.toInt := by
  have h := mt Int64.lt_iff_toInt_lt.2 h
  rw [len_int] at h
  refine ⟨⟨(List.take_of_length_le (by rw [nats_len]; omega)).symm, ?_⟩, by omega⟩
  rw [List.drop_of_length_le (by rw [nats_len]; omega)]
  exact List.eq_nil_of_length_eq_zero (by rw [nats_len]; omega)
theorem quarters_out {d out : Slice UInt8} {N : Int64} (q : quarters v d src r out N i) : (d.data.size : Int) + 6 ≤ out.data.size := by
  obtain ⟨-, ps, p1, p2, -⟩ := q
  have p2 := congrArg List.length p2
  simp only [List.length_append, List.length_replicate, two_length, List.length_take, List.length_map, Array.length_toList] at p2
  omega
theorem streamed_out {d x out : Slice UInt8} (q : streamed v d x out) : d.data.size ≤ out.data.size := by
  obtain ⟨bs, p2, -⟩ := q
  have p2 := congrArg List.length p2
  simp only [List.length_append, List.length_map, Array.length_toList] at p2
  omega
theorem low_byte {x : Int64} (h : 0 ≤ x.toInt) : (conv x : UInt8).toNat = x.toInt.toNat % 256 := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem high_int (x : Int64) : (x >>> 8).toInt = x.toInt / 256 := by
  show (x.toBitVec.sshiftRight' ((8 : Int64).toBitVec.smod 64)).toInt = _
  rw [BitVec.toInt_sshiftRight']; exact Int.shiftRight_eq_div_pow ..
/-- A stream that needs no size. -/
theorem quarters_last {N : Int64} (q : quarters v s.Out src r v.Out N i) (st : streamed v v.Out t o) (p : nats t = (nats r).take N.toInt.toNat ∧ nats r' = (nats r).drop N.toInt.toNat) (i0 : 0 ≤ i.toInt) (h4 : i < 4) (h3 : ¬ i < 3)
    (lim : ¬ 65535 < o.len - v.Out.len) (big : (o.data.size : Int) < 4611686018427387904) : quarters { actualTableLog := v.actualTableLog, cTable := v.cTable, Out := o } s.Out src r' o N (i + 1) := by
  have h4 : i.toInt < 4 := Int64.lt_iff_toInt_lt.1 h4
  have h3 : ¬ i.toInt < 3 := fun q => h3 (Int64.lt_iff_toInt_lt.2 q)
  have so := streamed_out st
  have ln : (o.len - v.Out.len).toInt = o.data.size - v.Out.data.size := by rw [sub_ok (by rw [len_int, len_int]; omega), len_int, len_int]
  have lim : ¬ 65535 < (o.len - v.Out.len).toInt := fun q => lim (Int64.lt_iff_toInt_lt.2 q)
  have st : Streamed (nats v.Out) (nats o) (nats t) (lens v) v.actualTableLog.toNat := st
  rw [p.1] at st
  show Quarters (nats s.Out) (nats src) (nats r') (nats o) (lens v) v.actualTableLog.toNat N.toInt.toNat (i + 1).toInt.toNat
  rw [p.2, show (i + 1).toInt.toNat = i.toInt.toNat + 1 by rw [next_int (by omega) (by omega)]; omega]
  exact Quarters.next q (by omega) st (by rw [nats_len, nats_len]; omega) (by rw [ite_eq_right (by omega)])
theorem places (i0 : 0 ≤ i.toInt) (h3 : i < 3) (hs : (s.Out.data.size : Int) < 1073741824) : (i * 2 + s.Out.len).toInt = s.Out.data.size + 2 * i.toInt ∧ (i * 2 + s.Out.len + 1).toInt = s.Out.data.size + 2 * i.toInt + 1 := by
  have h3 : i.toInt < 3 := Int64.lt_iff_toInt_lt.1 h3
  have z : Int64.toInt 2 = 2 := rfl
  have o : Int64.toInt 1 = 1 := rfl
  have l := len_int s.Out
  have a : (i * 2).toInt = i.toInt * 2 := by rw [Int64.toInt_mul, z, Int.bmod_eq_of_le] <;> omega
  have b : (i * 2 + s.Out.len).toInt = s.Out.data.size + 2 * i.toInt := by rw [add_ok (by omega), a, l]; omega
  exact ⟨b, by rw [add_ok (by omega), b, o]⟩
/-- A stream, with its size. -/
theorem quarters_next {N : Int64} (q : quarters v s.Out src r v.Out N i) (st : streamed v v.Out t o) (p : nats t = (nats r).take N.toInt.toNat ∧ nats r' = (nats r).drop N.toInt.toNat) (i0 : 0 ≤ i.toInt) (h3 : i < 3)
    (lim : ¬ 65535 < o.len - v.Out.len) (big : (o.data.size : Int) < 4611686018427387904) (s1 : o1.data.size = o.data.size) (e1 : ∀ k : Nat, o1.data[k]! = if k = (i * 2 + s.Out.len).toInt.toNat then conv (o.len - v.Out.len) else o.data[k]!)
    (s2 : o2.data.size = o1.data.size) (e2 : ∀ k : Nat, o2.data[k]! = if k = (i * 2 + s.Out.len + 1).toInt.toNat then conv ((o.len - v.Out.len) >>> 8) else o1.data[k]!) (hs : (s.Out.data.size : Int) < 1073741824) :
    quarters { actualTableLog := v.actualTableLog, cTable := v.cTable, Out := o2 } s.Out src r' o2 N (i + 1) := by
  obtain ⟨j1, j2⟩ := places i0 h3 hs
  have h3 : i.toInt < 3 := Int64.lt_iff_toInt_lt.1 h3
  have so := streamed_out st
  have ln : (o.len - v.Out.len).toInt = o.data.size - v.Out.data.size := by rw [sub_ok (by rw [len_int, len_int]; omega), len_int, len_int]
  have lim : ¬ 65535 < (o.len - v.Out.len).toInt := fun q => lim (Int64.lt_iff_toInt_lt.2 q)
  have hi : ((o.len - v.Out.len) >>> 8).toInt = (o.len - v.Out.len).toInt / 256 := high_int _
  have st : Streamed (nats v.Out) (nats o) (nats t) (lens v) v.actualTableLog.toNat := st
  rw [p.1] at st
  show Quarters (nats s.Out) (nats src) (nats r') (nats o2) (lens v) v.actualTableLog.toNat N.toInt.toNat (i + 1).toInt.toNat
  rw [p.2, show (i + 1).toInt.toNat = i.toInt.toNat + 1 by rw [next_int (by omega) (by omega)]; omega]
  refine Quarters.next q (by omega) st (by rw [nats_len, nats_len]; omega) ?_
  rw [ite_eq_left (by omega)]
  have n1 := nb_set s1 e1
  have n2 := nb_set s2 e2
  rw [n1, low_byte (by omega), low_byte (by omega), hi, ln, show (i * 2 + s.Out.len).toInt.toNat = s.Out.data.size + 2 * i.toInt.toNat by omega, show (i * 2 + s.Out.len + 1).toInt.toNat = s.Out.data.size + 2 * i.toInt.toNat + 1 by omega] at n2
  rw [nats_len, nats_len, nats_len, show o.data.size - v.Out.data.size = ((o.data.size : Int) - v.Out.data.size).toNat by omega, show ((o.data.size : Int) - v.Out.data.size).toNat / 256 = (((o.data.size : Int) - v.Out.data.size) / 256).toNat % 256 by omega]
  exact n2
/-- Six bytes for the sizes. -/
theorem quarters_start {N : Int64} (s1 : a1.data.size = s.Out.data.size + 1) (e1 : ∀ k : Nat, a1.data[k]! = if k = s.Out.data.size then 0 else s.Out.data[k]!) (s2 : a2.data.size = a1.data.size + 1) (e2 : ∀ k : Nat, a2.data[k]! = if k = a1.data.size then 0 else a1.data[k]!)
    (s3 : a3.data.size = a2.data.size + 1) (e3 : ∀ k : Nat, a3.data[k]! = if k = a2.data.size then 0 else a2.data[k]!) (s4 : a4.data.size = a3.data.size + 1) (e4 : ∀ k : Nat, a4.data[k]! = if k = a3.data.size then 0 else a3.data[k]!)
    (s5 : a5.data.size = a4.data.size + 1) (e5 : ∀ k : Nat, a5.data[k]! = if k = a4.data.size then 0 else a4.data[k]!) (s6 : a6.data.size = a5.data.size + 1) (e6 : ∀ k : Nat, a6.data[k]! = if k = a5.data.size then 0 else a5.data[k]!) :
    quarters { actualTableLog := s.actualTableLog, cTable := s.cTable, Out := a6 } s.Out src src a6 N 0 := by
  have e : nats a6 = nats s.Out ++ [0, 0, 0, 0, 0, 0] := by
    rw [fencgo.push_nats s6 e6, fencgo.push_nats s5 e5, fencgo.push_nats s4 e4, fencgo.push_nats s3 e3, fencgo.push_nats s2 e2, fencgo.push_nats s1 e1]; simp
  show Quarters (nats s.Out) (nats src) (nats src) (nats a6) _ _ _ 0
  rw [e]; exact Quarters.start
theorem quarters_done (q : quarters v s.Out src r v.Out ((src.len + 3) / 4) i) (h : ¬ i < 4) (h4 : i.toInt ≤ Int64.toInt 4) (h12 : ¬ src.len < 12) (hs : (src.data.size : Int) < 1073741824) : streamed4 v s.Out src v.Out := by
  obtain ⟨g1, g2⟩ := seg h12 hs
  have h : ¬ i.toInt < 4 := fun q => h (Int64.lt_iff_toInt_lt.2 q)
  have f : Int64.toInt 4 = 4 := rfl
  have q : Quarters (nats s.Out) (nats src) (nats r) (nats v.Out) (lens v) v.actualTableLog.toNat ((src.len + 3) / 4).toInt.toNat i.toInt.toNat := q
  rw [g1, show i.toInt.toNat = 4 by omega, show (((src.data.size : Int) + 3) / 4).toNat = ((nats src).length + 3) / 4 by rw [nats_len]; omega] at q
  exact q.done (by rw [nats_len]; omega)
end streamgo
