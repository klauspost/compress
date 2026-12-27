import encgo.encgo_gen
import fencgo.lemmasb
import Bridge.ShareNums
import Bridge.NumInt
/-! zstd's headers of blocks and of literals. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
/-! ### Numbers -/
theorem and_split (a b k : Nat) : a &&& b = 2 ^ k * (a / 2 ^ k &&& b / 2 ^ k) + (a % 2 ^ k &&& b % 2 ^ k) := by
  rw [← Nat.and_div_two_pow, ← Nat.and_mod_two_pow]; exact (Nat.div_add_mod ..).symm
theorem or_split (a b k : Nat) : a ||| b = 2 ^ k * (a / 2 ^ k ||| b / 2 ^ k) + (a % 2 ^ k ||| b % 2 ^ k) := by
  rw [← Nat.or_div_two_pow, ← Nat.or_mod_two_pow]; exact (Nat.div_add_mod ..).symm
/-- Bits behind all others. -/
theorem or_add {a b : Nat} (k : Nat) (h : a < 2 ^ k) : a ||| 2 ^ k * b = a + 2 ^ k * b := by
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem or_low : ∀ (l : Fin 2) (t : Fin 4), (l.val + 2 * t.val) ||| 1 = 1 + 2 * t.val := by decide
theorem and_low : ∀ (l : Fin 2) (t : Fin 4), (l.val + 2 * t.val) &&& 6 = 2 * t.val := by decide
theorem and_type : ∀ (l : Fin 2) (t : Fin 4), (l.val + 2 * t.val) &&& 1 = l.val := by decide
theorem or_type : ∀ (l : Fin 2) (t : Fin 4), l.val ||| (2 * t.val) = l.val + 2 * t.val := by decide
theorem all21 {s : Nat} (h : s < 2 ^ 21) : s &&& 2097151 = s := by
  rw [show 2097151 = 2 ^ 21 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
section
variable {h : UInt32} {l t s : Nat} (hl : l < 2) (ht : t < 4) (hs : s < 2 ^ 21) (e : h.toNat = l + 2 * t + 8 * s)
include hl ht hs e
theorem last_one : (h ||| 1).toNat = 1 + 2 * t + 8 * s := by
  have a := or_low ⟨l, hl⟩ ⟨t, ht⟩; dsimp only at a
  rw [UInt32.toNat_or, e, or_split _ _ 3, show (l + 2 * t + 8 * s) / 2 ^ 3 = s by omega, show (l + 2 * t + 8 * s) % 2 ^ 3 = l + 2 * t by omega]
  show 2 ^ 3 * (s ||| 0) + ((_ : Nat) ||| 1) = _
  rw [Nat.or_zero, a]; omega
theorem last_zero : (h &&& 16777214).toNat = 2 * t + 8 * s := by
  have a := and_low ⟨l, hl⟩ ⟨t, ht⟩; dsimp only at a
  rw [UInt32.toNat_and, e, and_split _ _ 3, show (l + 2 * t + 8 * s) / 2 ^ 3 = s by omega, show (l + 2 * t + 8 * s) % 2 ^ 3 = l + 2 * t by omega]
  show 2 ^ 3 * (s &&& 2097151) + ((_ : Nat) &&& 6) = _
  rw [all21 hs, a]; omega
theorem type_of {v : UInt8} (hv : v.toNat < 4) : ((h &&& (16777209 : UInt32)) ||| (conv (v <<< 1) : UInt32)).toNat = l + 2 * v.toNat + 8 * s := by
  have a := and_type ⟨l, hl⟩ ⟨t, ht⟩; dsimp only at a
  have b := or_type ⟨l, hl⟩ ⟨v.toNat, hv⟩; dsimp only at b
  have c : (conv (v <<< 1) : UInt32).toNat = 2 * v.toNat := by
    rw [conv8_32, UInt8.toNat_shiftLeft]; show v.toNat <<< 1 % 2 ^ 8 = _; rw [Nat.shiftLeft_eq]; omega
  have d : (h &&& 16777209).toNat = l + 8 * s := by
    rw [UInt32.toNat_and, e, and_split _ _ 3, show (l + 2 * t + 8 * s) / 2 ^ 3 = s by omega, show (l + 2 * t + 8 * s) % 2 ^ 3 = l + 2 * t by omega]
    show 2 ^ 3 * (s &&& 2097151) + ((_ : Nat) &&& 1) = _
    rw [all21 hs, a]; omega
  rw [UInt32.toNat_or, c, d, or_split _ _ 3, show (l + 8 * s) / 2 ^ 3 = s by omega, show (l + 8 * s) % 2 ^ 3 = l by omega, show 2 * v.toNat / 2 ^ 3 = 0 by omega, show 2 * v.toNat % 2 ^ 3 = 2 * v.toNat by omega,
    Nat.or_zero, b]; omega
theorem size_of {v : UInt32} (hv : v.toNat < 2097152) : ((h &&& (7 : UInt32)) ||| v <<< 3).toNat = l + 2 * t + 8 * v.toNat := by
  have c : (v <<< 3).toNat = 2 ^ 3 * v.toNat := by
    rw [UInt32.toNat_shiftLeft]; show v.toNat <<< 3 % 2 ^ 32 = _; rw [Nat.shiftLeft_eq]; omega
  have d : (h &&& 7).toNat = l + 2 * t := by
    rw [UInt32.toNat_and, e]; show (_ : Nat) &&& (2 ^ 3 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [UInt32.toNat_or, c, d, or_add 3 (by omega)]
end
/-! ### The header of a block -/
theorem blockHeader.setLast'.correct : blockHeader.setLast'.spec := by
  intro h b
  vcgen [blockHeader.setLast']
  all_goals w_ptr h
  all_goals first
    | (unfold lastSet; intro l t s hl ht hs e; exact last_one hl ht hs e)
    | (have q := Bool.eq_false_iff.2 (a! : ¬ b = true); subst q; unfold lastSet; intro l t s hl ht hs e; rw [last_zero hl ht hs e]; show _ = 0 + _ + _; omega)
    | skip
go_spec blockHeader.setLast'.correct
theorem blockHeader.setSize'.correct : blockHeader.setSize'.spec := by
  intro h v
  vcgen [blockHeader.setSize']
  all_goals w_ptr h
  all_goals first | (unfold sizeSet; intro l t s hl ht hs e; exact size_of hl ht hs e (by omega)) | skip
go_spec blockHeader.setSize'.correct
theorem blockHeader.setType'.correct : blockHeader.setType'.spec := by
  intro h v
  vcgen [blockHeader.setType']
  all_goals w_ptr h
  all_goals first | (unfold typeSet; intro l t s hl ht hs e; exact type_of hl ht hs e (by omega)) | skip
go_spec blockHeader.setType'.correct
theorem byte32 {h n : UInt32} (k : Nat) (hn : n.toNat = k) (l : k < 32) : (conv (h >>> n) : UInt8).toNat = h.toNat / 2 ^ k % 256 := by
  rw [conv32_8, shr_nat h n (by omega), hn]
/-- The bytes that are added, one by one. -/
theorem Added.one {a b : Slice UInt8} {x : UInt8} {l : List Nat} {n : Nat} (h : b.data.size = a.data.size + 1) (e : ∀ k : Nat, b.data[k]! = if k = a.data.size then x else a.data[k]!) (hx : x.toNat = n) (g : fencgo.nats a = l) :
    fencgo.nats b = l ++ [n] := by rw [fencgo.push_nats h e, g, hx]
theorem le_shift (h k n : Nat) : le (k + 1) h = [h % 256] ++ le k (h / 256) := rfl
theorem blockHeader.appendTo'.correct : blockHeader.appendTo'.spec := by
  intro h b
  vcgen [blockHeader.appendTo']
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals first
    | omega
    | (unfold behind
       refine (Added.one a! a! (byte32 16 rfl (by decide)) (Added.one a! a! (byte32 8 rfl (by decide)) (Added.one a! a! (conv32_8 h) rfl))).trans ?_
       simp [le, Nat.div_div_eq_div_mul])
    | skip
go_spec blockHeader.appendTo'.correct
/-! ### The header of the literals -/
theorem len_zero {r : Int64} (h : r.toInt = 0) : 0 ≤ r.toInt ∧ ∀ k : Nat, k ≤ 32 → (r.toInt ≤ k ↔ (0 : UInt32).toNat < 2 ^ k) :=
  ⟨by omega, fun k _ => ⟨fun _ => Nat.two_pow_pos k, fun _ => by omega⟩⟩
theorem len_of {r : Int64} {v : UInt32} (z : ¬ v = 0) (h : (r - 1).toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32) : 0 ≤ r.toInt ∧ ∀ k : Nat, k ≤ 32 → (r.toInt ≤ k ↔ v.toNat < 2 ^ k) := by
  have o : Int64.toInt 1 = 1 := rfl
  have e : r.toInt = Nat.log2 v.toNat + 1 := by
    have q : r = (r - 1) + 1 := (Int64.sub_add_cancel r 1).symm
    rw [q, add_ok, o] <;> (try rw [o]) <;> omega
  refine ⟨by omega, fun k _ => ?_⟩
  rw [← Nat.log2_lt fun q => z (UInt32.toNat_inj.1 q), e]; omega
theorem len32 : ∀ v : UInt32, ⦃True⦄ Go2Lean.Bits.Len32 v ⦃fun r => 0 ≤ r.toInt ∧ ∀ k : Nat, k ≤ 32 → (r.toInt ≤ (k : Int) ↔ v.toNat < 2 ^ k)⦄ := by
  intro v
  by_cases z : v = 0
  · subst z
    vcgen [Go2Lean.Bits.Len32]
    all_goals go_zeta
    all_goals z_dead
    all_goals z_ptr
    all_goals first
      | decide +kernel
      | (refine (len_zero ?_).2 _ a!; decide +kernel)
  have n : ¬ (v.toNat : Int) = 0 := fun q => z (UInt32.toNat_inj.1 (by show _ = 0; omega))
  vcgen [Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | with_reducible exact (byte_idx _).1
    | with_reducible exact (byte_idx _).2
    | with_reducible exact (len_of z (bits_4 a! a!)).1
    | with_reducible exact (len_of z (bits_4 a! a!)).2 _ a!
    | with_reducible exact (len_of z (bits_3 a! a!)).1
    | with_reducible exact (len_of z (bits_3 a! a!)).2 _ a!
    | with_reducible exact (len_of z (bits_2 a! a!)).1
    | with_reducible exact (len_of z (bits_2 a! a!)).2 _ a!
    | with_reducible exact (len_of z (bits_1 n a!)).1
    | with_reducible exact (len_of z (bits_1 n a!)).2 _ a!
/-- The bytes do not see what is above them. -/
theorem le_add (k a b : Nat) : le k (a + 256 ^ k * b) = le k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have e : 256 ^ (k + 1) * b = 256 * (256 ^ k * b) := by rw [Nat.pow_succ, Nat.mul_comm _ 256, Nat.mul_assoc]
    show (a + _) % 256 :: le k ((a + _) / 256) = a % 256 :: le k (a / 256)
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide), ih]
theorem top_bits {v k : Nat} (h : v < 2 ^ 60) : (v + 2 ^ 60 * k) / 2 ^ 60 = k ∧ (v + 2 ^ 60 * k) % 4 = v % 4 := by omega
theorem le_top {v k : Nat} (h : v < 2 ^ 60) (hk : k ≤ 5) : le ((v + 2 ^ 60 * k) / 2 ^ 60) (v + 2 ^ 60 * k) = le k v := by
  rw [(top_bits h).1]
  have e : 2 ^ 60 * k = 256 ^ k * (2 ^ (60 - 8 * k) * k) := by
    rw [← Nat.mul_assoc, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add, show 8 * k + (60 - 8 * k) = 60 by omega]
  rw [e, le_add]
theorem shl64 {x : Int64} {b : UInt64} (k : Nat) (hb : b.toNat = k) (h0 : 0 ≤ x.toInt) (h : x.toInt < 524288) (hk : k ≤ 22) : ((conv x : UInt64) <<< b).toNat = 2 ^ k * x.toInt.toNat := by
  have p : 2 ^ k ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) hk
  have q := Nat.mul_le_mul p (show x.toInt.toNat ≤ 524288 by omega)
  rw [UInt64.toNat_shiftLeft, conv_count64 h0, hb, Nat.mod_eq_of_lt (show k < 64 by omega), Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
theorem and3 (h : UInt64) : (h &&& (3 : UInt64)).toNat = h.toNat % 4 := by
  rw [UInt64.toNat_and]; show (_ : Nat) &&& (2 ^ 2 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
section
variable {h : UInt64} {n c r q : Int64} (R : 0 ≤ r.toInt ∧ ∀ k : Nat, k ≤ 32 → (r.toInt ≤ k ↔ (conv n : UInt32).toNat < 2 ^ k)) (h0 : 0 ≤ n.toInt) (h1 : n.toInt < 524288)
include R h0 h1
theorem under (k : Nat) (hk : k ≤ 32) : r.toInt ≤ k ↔ n.toInt < ((2 ^ k : Nat) : Int) := by
  rw [R.2 k hk, conv_count h0 (by omega)]; omega
theorem sized_1 (b : r < 5) : rawSized h ((h &&& (3 : UInt64)) ||| (((conv n : UInt64) <<< 3) ||| (1152921504606846976 : UInt64))) n := by
  have b := Int64.lt_iff_toInt_lt.1 b; change _ < (5 : Int) at b
  have l := (under R h0 h1 4 (by decide)).1 (by omega)
  have e : ((h &&& (3 : UInt64)) ||| (((conv n : UInt64) <<< 3) ||| (1152921504606846976 : UInt64))).toNat = (h.toNat % 4 + 8 * n.toInt.toNat) + 2 ^ 60 * 1 := by
    rw [UInt64.toNat_or, UInt64.toNat_or, and3, shl64 3 rfl h0 h1 (by decide), ← Nat.or_assoc, or_add 3 (by omega)]
    exact or_add (b := 1) 60 (by omega)
  unfold rawSized; rw [e]
  have t := top_bits (v := h.toNat % 4 + 8 * n.toInt.toNat) (k := 1) (by omega)
  exact ⟨.inl ⟨by omega, le_top (by omega) (by decide)⟩, by omega, by omega, by omega⟩
theorem sized_2 (b : r < 12) : rawSized h ((h &&& (3 : UInt64)) ||| (((4 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| (2305843009213693952 : UInt64))) n := by
  have b := Int64.lt_iff_toInt_lt.1 b; change _ < (12 : Int) at b
  have l := (under R h0 h1 11 (by decide)).1 (by omega)
  have e : ((h &&& (3 : UInt64)) ||| (((4 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| (2305843009213693952 : UInt64))).toNat = (h.toNat % 4 + 4 + 16 * n.toInt.toNat) + 2 ^ 60 * 2 := by
    rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, and3, shl64 4 rfl h0 h1 (by decide), ← Nat.or_assoc, ← Nat.or_assoc, show (h.toNat % 4 ||| (4 : UInt64).toNat) = h.toNat % 4 + 4 from or_add (b := 1) 2 (by omega),
      or_add 4 (by omega)]
    exact or_add (b := 2) 60 (by omega)
  unfold rawSized; rw [e]
  have t := top_bits (v := h.toNat % 4 + 4 + 16 * n.toInt.toNat) (k := 2) (by omega)
  exact ⟨.inr (.inl ⟨by omega, le_top (by omega) (by decide)⟩), by omega, by omega, by omega⟩
theorem sized_3 : rawSized h ((h &&& (3 : UInt64)) ||| (((12 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| (3458764513820540928 : UInt64))) n := by
  have e : ((h &&& (3 : UInt64)) ||| (((12 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| (3458764513820540928 : UInt64))).toNat = (h.toNat % 4 + 12 + 16 * n.toInt.toNat) + 2 ^ 60 * 3 := by
    rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, and3, shl64 4 rfl h0 h1 (by decide), ← Nat.or_assoc, ← Nat.or_assoc, show (h.toNat % 4 ||| (12 : UInt64).toNat) = h.toNat % 4 + 12 from or_add (b := 3) 2 (by omega),
      or_add 4 (by omega)]
    exact or_add (b := 3) 60 (by omega)
  unfold rawSized; rw [e]
  have t := top_bits (v := h.toNat % 4 + 12 + 16 * n.toInt.toNat) (k := 3) (by omega)
  exact ⟨.inr (.inr ⟨by omega, le_top (by omega) (by decide)⟩), by omega, by omega, by omega⟩
theorem fits_20 (b : ¬ r < 20) : False := by
  have b : ¬ r.toInt < 20 := fun q => b (Int64.lt_iff_toInt_lt.2 q)
  have l := (under R h0 h1 19 (by decide)).2 (by omega)
  omega
end
theorem literalsHeader.setType'.correct : literalsHeader.setType'.spec := by
  intro h t
  vcgen [literalsHeader.setType']
  all_goals w_ptr h
  all_goals first
    | (unfold kind
       have a := t.toNat_lt
       have g := h.toNat_lt
       rw [UInt64.toNat_or, UInt64.toNat_and, conv8_64, and_split _ _ 2, or_split _ _ 2]
       show 2 ^ 2 * ((2 ^ 2 * (h.toNat / 2 ^ 2 &&& (2 ^ 62 - 1)) + (h.toNat % 2 ^ 2 &&& 0)) / 2 ^ 2 ||| t.toNat / 2 ^ 2) + ((2 ^ 2 * (h.toNat / 2 ^ 2 &&& (2 ^ 62 - 1)) + (h.toNat % 2 ^ 2 &&& 0)) % 2 ^ 2 ||| t.toNat % 2 ^ 2) = _
       rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_zero, Nat.add_zero, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right, show t.toNat / 2 ^ 2 = 0 by omega, Nat.or_zero, Nat.zero_or]; omega)
    | skip
go_spec literalsHeader.setType'.correct
theorem literalsHeader.setSize'.correct : literalsHeader.setSize'.spec := by
  intro h n
  vcgen [literalsHeader.setSize', len32]
  all_goals w_ptr h
  all_goals first
    | with_reducible exact sized_1 (And.symm ⟨a!, a!⟩) a! a! a!
    | with_reducible exact sized_2 (And.symm ⟨a!, a!⟩) a! a! a!
    | with_reducible exact sized_3 (And.symm ⟨a!, a!⟩) a! a!
    | with_reducible exact (fits_20 (And.symm ⟨a!, a!⟩) a! a! a!).elim
    | skip
go_spec literalsHeader.setSize'.correct
/-- The fields of the longer header, each behind the one before. -/
theorem pack {a f n c i k : Nat} (ha : a < 4) (hf : f < 4) (hn : n < 2 ^ i) (hc : a + 4 * f + 16 * n + 2 ^ (4 + i) * c < 2 ^ 60) :
    ((a ||| 2 ^ 2 * f) ||| (2 ^ 4 * n ||| 2 ^ (4 + i) * c)) ||| 2 ^ 60 * k = a + 4 * f + 16 * n + 2 ^ (4 + i) * c + 2 ^ 60 * k := by
  have e : 2 ^ (4 + i) = 16 * 2 ^ i := Nat.pow_add 2 4 i
  rw [or_add 2 ha, ← Nat.or_assoc, or_add 4 (by omega), or_add (4 + i) (by rw [e]; omega), or_add 60 (by omega)]
section
variable {h : UInt64} {n c r q : Int64} {single : Bool} (R : 0 ≤ r.toInt ∧ ∀ k : Nat, k ≤ 32 → (r.toInt ≤ k ↔ (conv c : UInt32).toNat < 2 ^ k)) (Q : 0 ≤ q.toInt ∧ ∀ k : Nat, k ≤ 32 → (q.toInt ≤ k ↔ (conv n : UInt32).toNat < 2 ^ k))
  (c0 : 0 ≤ c.toInt) (c1 : c.toInt < 262144) (n0 : 0 ≤ n.toInt) (n1 : n.toInt < 262144)
include R Q c0 c1 n0 n1
theorem both (k : Nat) (hk : k ≤ 32) : (r.toInt ≤ k ∧ q.toInt ≤ k) ↔ (c.toInt < ((2 ^ k : Nat) : Int) ∧ n.toInt < ((2 ^ k : Nat) : Int)) := by
  rw [under R c0 (by omega) k hk, under Q n0 (by omega) k hk]
theorem le_both (k : Nat) (hk : k ≤ 32) (x : n.toInt.toNat < 2 ^ k ∧ c.toInt.toNat < 2 ^ k) : r.toInt ≤ k ∧ q.toInt ≤ k := (both R Q c0 c1 n0 n1 k hk).2 (by omega)
theorem sizes_1 (b : r ≤ 10 ∧ q ≤ 10) : (single = true → packSized h ((h &&& (3 : UInt64)) ||| ((((conv n : UInt64) <<< 4) ||| ((conv c : UInt64) <<< 14)) ||| (3458764513820540928 : UInt64))) c n single) ∧
    (¬ single = true → packSized h (((h &&& (3 : UInt64)) ||| (4 : UInt64)) ||| ((((conv n : UInt64) <<< 4) ||| ((conv c : UInt64) <<< 14)) ||| (3458764513820540928 : UInt64))) c n single) := by
  obtain ⟨l1, l2⟩ := (both R Q c0 c1 n0 n1 10 (by decide)).1 ⟨Int64.le_iff_toInt_le.1 b.1, Int64.le_iff_toInt_le.1 b.2⟩
  have H := h.toNat_lt
  have t (f : Nat) (hf : f < 4) := top_bits (v := h.toNat % 4 + 4 * f + 16 * n.toInt.toNat + 2 ^ (4 + 10) * c.toInt.toNat) (k := 3) (by omega)
  have g (f : Nat) (hf : f < 4) := pack (k := 3) (i := 10) (n := n.toInt.toNat) (c := c.toInt.toNat) (show h.toNat % 4 < 4 by omega) hf (by omega) (by omega)
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have e : ((h &&& (3 : UInt64)) ||| ((((conv n : UInt64) <<< 4) ||| ((conv c : UInt64) <<< 14)) ||| (3458764513820540928 : UInt64))).toNat = h.toNat % 4 + 4 * 0 + 16 * n.toInt.toNat + 2 ^ (4 + 10) * c.toInt.toNat + 2 ^ 60 * 3 := by
      rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, and3, shl64 4 rfl n0 (by omega) (by decide), shl64 14 rfl c0 (by omega) (by decide), ← Nat.or_assoc]
      have g := g 0 (by decide)
      rw [show h.toNat % 4 ||| 2 ^ 2 * 0 = h.toNat % 4 from Nat.or_zero _] at g; exact g
    have t := t 0 (by decide)
    unfold packSized; rw [e]
    refine ⟨.inl ⟨by omega, by omega, (le_top (by omega) (by decide)).trans ?_⟩, t.1.trans (packLen_1 (by omega) (by omega)).symm, by omega⟩
    rw [z]; exact congrArg _ (by show _ = _ + 0 + _ + _; omega)
  · have e : (((h &&& (3 : UInt64)) ||| (4 : UInt64)) ||| ((((conv n : UInt64) <<< 4) ||| ((conv c : UInt64) <<< 14)) ||| (3458764513820540928 : UInt64))).toNat = h.toNat % 4 + 4 * 1 + 16 * n.toInt.toNat + 2 ^ (4 + 10) * c.toInt.toNat + 2 ^ 60 * 3 := by
      rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, and3, shl64 4 rfl n0 (by omega) (by decide), shl64 14 rfl c0 (by omega) (by decide), ← Nat.or_assoc]
      exact (g 1 (by decide))
    have t := t 1 (by decide)
    unfold packSized; rw [e]
    refine ⟨.inl ⟨by omega, by omega, (le_top (by omega) (by decide)).trans ?_⟩, t.1.trans (packLen_1 (by omega) (by omega)).symm, by omega⟩
    rw [Bool.eq_false_iff.2 z]; exact congrArg _ (by show _ = _ + 4 + _ + _; omega)
theorem sizes_2 (m : ¬ (r ≤ 10 ∧ q ≤ 10)) (b : r ≤ 14 ∧ q ≤ 14) (z : ¬ single = true) : packSized h ((h &&& (3 : UInt64)) ||| ((((8 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| ((conv c : UInt64) <<< 18)) ||| (4611686018427387904 : UInt64))) c n single := by
  obtain ⟨l1, l2⟩ := (both R Q c0 c1 n0 n1 14 (by decide)).1 ⟨Int64.le_iff_toInt_le.1 b.1, Int64.le_iff_toInt_le.1 b.2⟩
  have t := top_bits (v := h.toNat % 4 + 4 * 2 + 16 * n.toInt.toNat + 2 ^ (4 + 14) * c.toInt.toNat) (k := 4) (by omega)
  have g := pack (k := 4) (i := 14) (n := n.toInt.toNat) (c := c.toInt.toNat) (show h.toNat % 4 < 4 by omega) (show 2 < 4 by decide) (by omega) (by omega)
  have e : ((h &&& (3 : UInt64)) ||| ((((8 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| ((conv c : UInt64) <<< 18)) ||| (4611686018427387904 : UInt64))).toNat = h.toNat % 4 + 4 * 2 + 16 * n.toInt.toNat + 2 ^ (4 + 14) * c.toInt.toNat + 2 ^ 60 * 4 := by
    rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, and3, shl64 4 rfl n0 (by omega) (by decide), shl64 18 rfl c0 (by omega) (by decide), ← Nat.or_assoc, ← Nat.or_assoc, ← Nat.or_assoc]
    rw [← Nat.or_assoc] at g; exact g
  unfold packSized; rw [e, Bool.eq_false_iff.2 z]
  refine ⟨.inr ⟨rfl, .inl ⟨by omega, by omega, (le_top (by omega) (by decide)).trans (congrArg _ (by omega))⟩⟩, t.1.trans (packLen_2 (fun x => m ((le_both R Q c0 c1 n0 n1 10 (by decide) x).imp Int64.le_iff_toInt_le.2 Int64.le_iff_toInt_le.2)) (by omega) (by omega)).symm, by omega⟩
theorem sizes_3 (m : ¬ (r ≤ 14 ∧ q ≤ 14)) (z : ¬ single = true) : packSized h ((h &&& (3 : UInt64)) ||| ((((12 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| ((conv c : UInt64) <<< 22)) ||| (5764607523034234880 : UInt64))) c n single := by
  have t := top_bits (v := h.toNat % 4 + 4 * 3 + 16 * n.toInt.toNat + 2 ^ (4 + 18) * c.toInt.toNat) (k := 5) (by omega)
  have g := pack (k := 5) (i := 18) (n := n.toInt.toNat) (c := c.toInt.toNat) (show h.toNat % 4 < 4 by omega) (show 3 < 4 by decide) (by omega) (by omega)
  have e : ((h &&& (3 : UInt64)) ||| ((((12 : UInt64) ||| ((conv n : UInt64) <<< 4)) ||| ((conv c : UInt64) <<< 22)) ||| (5764607523034234880 : UInt64))).toNat = h.toNat % 4 + 4 * 3 + 16 * n.toInt.toNat + 2 ^ (4 + 18) * c.toInt.toNat + 2 ^ 60 * 5 := by
    rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, and3, shl64 4 rfl n0 (by omega) (by decide), shl64 22 rfl c0 (by omega) (by decide), ← Nat.or_assoc, ← Nat.or_assoc, ← Nat.or_assoc]
    rw [← Nat.or_assoc] at g; exact g
  unfold packSized; rw [e, Bool.eq_false_iff.2 z]
  refine ⟨.inr ⟨rfl, .inr ⟨by omega, by omega, (le_top (by omega) (by decide)).trans (congrArg _ (by omega))⟩⟩, t.1.trans (packLen_3 (fun x => m ((le_both R Q c0 c1 n0 n1 14 (by decide) x).imp Int64.le_iff_toInt_le.2 Int64.le_iff_toInt_le.2))).symm, by omega⟩
theorem not_18 (b : ¬ (r ≤ 18 ∧ q ≤ 18)) : False := by
  obtain ⟨l1, l2⟩ := (both R Q c0 c1 n0 n1 18 (by decide)).2 (by omega)
  exact b ⟨Int64.le_iff_toInt_le.2 l1, Int64.le_iff_toInt_le.2 l2⟩
theorem not_single (b : ¬ (r ≤ 10 ∧ q ≤ 10)) (s : single = true → c.toInt < 1024 ∧ n.toInt < 1024) (z : single = true) : False := by
  obtain ⟨l1, l2⟩ := (both R Q c0 c1 n0 n1 10 (by decide)).2 (s z)
  exact b ⟨Int64.le_iff_toInt_le.2 l1, Int64.le_iff_toInt_le.2 l2⟩
end
theorem short_out {c n : Int64} {b : Bool} (h : short c n b) (z : b = true) : c.toInt < 1024 ∧ n.toInt < 1024 := h z
theorem not_not {b : Bool} (h : (!b) = true) : ¬ b = true := by simpa using h
theorem is_true {b : Bool} (h : ¬ (!b) = true) : b = true := by simpa using h
theorem literalsHeader.setSizes'.correct : literalsHeader.setSizes'.spec := by
  intro h c n s
  vcgen [literalsHeader.setSizes', len32]
  all_goals w_ptr h
  all_goals first
    | with_reducible exact (sizes_1 (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! ⟨a!, a!⟩).1 (is_true a!)
    | with_reducible exact (sizes_1 (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! ⟨a!, a!⟩).2 (not_not a!)
    | with_reducible exact sizes_2 (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! a! ⟨a!, a!⟩ (not_not a!)
    | with_reducible exact sizes_2 (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! a! ⟨a!, a!⟩ a!
    | with_reducible exact sizes_3 (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! a! a!
    | with_reducible exact sizes_3 (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! a! (not_not a!)
    | with_reducible exact (not_18 (c := c) (n := n) (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! a!).elim
    | with_reducible exact (not_single (single := true) (c := c) (n := n) (And.symm ⟨a!, a!⟩) (And.symm ⟨a!, a!⟩) a! a! a! a! a! (short_out a!) rfl).elim
    | skip
go_spec literalsHeader.setSizes'.correct
theorem byte64 {h n : UInt64} (k : Nat) (hn : n.toNat = k) (l : k < 64) : (conv (h >>> n) : UInt8).toNat = h.toNat / 2 ^ k % 256 := by
  rw [fencgo.byte_at h n (by omega), hn]
theorem long_nat (h : UInt64) : (h >>> 60).toNat = h.toNat / 2 ^ 60 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
theorem long_eq {h : UInt64} (k : UInt8) (e : (conv (h >>> 60) : UInt8) = k) : h.toNat / 2 ^ 60 = k.toNat := by
  have g := h.toNat_lt
  rw [← e, fencgo.conv64_8, long_nat]; omega
theorem not_long {h : UInt64} (c : counted h) (n1 : ¬ (conv (h >>> 60) : UInt8) = 1) (n2 : ¬ (conv (h >>> 60) : UInt8) = 2) (n3 : ¬ (conv (h >>> 60) : UInt8) = 3) (n4 : ¬ (conv (h >>> 60) : UInt8) = 4) (n5 : ¬ (conv (h >>> 60) : UInt8) = 5) : False := by
  obtain ⟨a, b⟩ := c
  have g := h.toNat_lt
  have e : (conv (h >>> 60) : UInt8).toNat = h.toNat / 2 ^ 60 := by rw [fencgo.conv64_8, long_nat]; omega
  have n (k : UInt8) (q : ¬ (conv (h >>> 60) : UInt8) = k) : h.toNat / 2 ^ 60 ≠ k.toNat := fun p => q (UInt8.toNat_inj.1 (e.trans p))
  have := n 1 n1; have := n 2 n2; have := n 3 n3; have := n 4 n4; have := n 5 n5
  simp only [UInt8.reduceToNat] at *; omega
theorem literalsHeader.appendTo'.correct : literalsHeader.appendTo'.spec := by
  intro h b
  vcgen [literalsHeader.appendTo']
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals first
    | with_reducible exact (not_long a! a! a! a! a! a!).elim
    | omega
    | (unfold follows; rw [long_eq _ a!]
       have b1 := fencgo.conv64_8 h; have b2 := byte64 (h := h) (n := 8) 8 rfl (by decide); have b3 := byte64 (h := h) (n := 16) 16 rfl (by decide); have b4 := byte64 (h := h) (n := 24) 24 rfl (by decide); have b5 := byte64 (h := h) (n := 32) 32 rfl (by decide)
       first
         | refine (Added.one a! a! b1 rfl).trans ?_
         | refine (Added.one a! a! b2 (Added.one a! a! b1 rfl)).trans ?_
         | refine (Added.one a! a! b3 (Added.one a! a! b2 (Added.one a! a! b1 rfl))).trans ?_
         | refine (Added.one a! a! b4 (Added.one a! a! b3 (Added.one a! a! b2 (Added.one a! a! b1 rfl)))).trans ?_
         | refine (Added.one a! a! b5 (Added.one a! a! b4 (Added.one a! a! b3 (Added.one a! a! b2 (Added.one a! a! b1 rfl))))).trans ?_
       simp [le, Nat.div_div_eq_div_mul])
    | skip
go_spec literalsHeader.appendTo'.correct
theorem literalsHeader.size'.correct : literalsHeader.size'.spec := by
  intro h
  vcgen [literalsHeader.size']
  all_goals go_zeta
  all_goals first
    | (unfold long; have g := h.toNat_lt; rw [conv64_i (by rw [long_nat]; omega), long_nat])
    | skip
go_spec literalsHeader.size'.correct
end encgo
