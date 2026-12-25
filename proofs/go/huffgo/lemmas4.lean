import huffgo.main
open Go2Lean Std.WP
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace huffgo
open Zstd.Huff

/-! `TrailingZeros64`, for what the assembly leaves in `value`. -/
theorem lowest {x : UInt64} {c : Nat} (hc : c ≤ 7) (h : x.toNat % 2 ^ (c + 1) = 2 ^ c) : x &&& -x = UInt64.ofNat (2 ^ c) := by
  have hx := x.toNat_lt
  have p1 : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have p0 := Nat.two_pow_pos c
  have p2 : 2 ^ (c + 1) * 2 ^ (63 - c) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have p3 : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
  have p4 : 2 ^ c ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hc
  obtain ⟨q, e⟩ : ∃ q, x.toNat = 2 ^ (c + 1) * q + 2 ^ c := ⟨x.toNat / 2 ^ (c + 1), by have := Nat.div_add_mod x.toNat (2 ^ (c + 1)); omega⟩
  have hq : q < 2 ^ (63 - c) := by
    refine Nat.lt_of_not_le fun l => ?_
    have := Nat.mul_le_mul_left (2 ^ (c + 1)) l; omega
  have n : (-x).toNat = 2 ^ (c + 1) * (2 ^ (63 - c) - (q + 1)) + 2 ^ c := by
    have m := Nat.mul_sub (2 ^ (c + 1)) (2 ^ (63 - c)) (q + 1)
    have l := Nat.mul_le_mul_left (2 ^ (c + 1)) (Nat.succ_le_of_lt hq)
    rw [Nat.succ_eq_add_one, Nat.mul_succ] at l
    rw [Nat.mul_succ] at m
    rw [UInt64.toNat_neg, m, p2, e]
    show (2 ^ 64 - _) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine UInt64.toNat_inj.1 ?_
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), n, e]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ p1, Nat.testBit_two_pow_mul_add _ p1]
  split
  · simp
  · rw [Nat.testBit_two_pow_sub_succ hq, Nat.testBit_two_pow]
    by_cases b : q.testBit (j - (c + 1)) <;> simp [b] <;> omega
theorem ntz : ∀ c : Fin 8, (conv (Go2Lean.Bits.deBruijn64tab.data[(conv ((UInt64.ofNat (2 ^ c.val) * 285870213051353865) >>> 58) : Int64).toInt.toNat]!) : Int64).toInt = c.val := by decide +kernel
theorem index58 (x : UInt64) : 0 ≤ (conv (x >>> 58) : Int64).toInt ∧ (conv (x >>> 58) : Int64).toInt < 64 := by
  have e := shr x 58 (by decide)
  have := x.toNat_lt
  have e : (x >>> 58).toNat = x.toNat / 2 ^ 58 := e
  rw [conv64_i (by omega), e]; omega
theorem zeros (x : UInt64) : ⦃ True ⦄ Go2Lean.Bits.TrailingZeros64 x ⦃ fun r => ∀ c : Nat, c ≤ 7 → x.toNat % 2 ^ (c + 1) = 2 ^ c → r.toInt = (c : Int) ⦄ := by
  vcgen [Go2Lean.Bits.TrailingZeros64]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  · rename_i c hc h; exact absurd h (by rw [show UInt64.toNat 0 = 0 from rfl, Nat.zero_mod]; exact Nat.ne_of_lt (Nat.two_pow_pos c))
  · exact (index58 _).1
  · have := (index58 ((x &&& -x) * 285870213051353865)).2; rw [Go2Lean.Bits.deBruijn64tab.size_eq]; exact this
  · rename_i c hc h; rw [lowest hc h]; exact ntz ⟨c, by omega⟩
theorem scont_low {N o c : Nat} (h : c ≤ 7) : scont N o c % 2 ^ (c + 1) = 2 ^ c := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, scont_bit, Nat.testBit_two_pow]
  by_cases a : j = c
  · subst a; simp; omega
  · simp [a, show ¬ c = j by omega]; omega

/-! `restoreFromAsm`. -/
theorem conv64_s (x : UInt64) : (conv x : Int64).toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else x.toNat - 2 ^ 64 := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, Int64.toInt_ofInt]
  rw [Int.bmod_def, show ((Int64.size : Nat) : Int) = 2 ^ 64 from rfl]; split <;> split <;> omega
theorem conv_i64 {x : Int64} (h : 0 ≤ x.toInt) : ((conv x : UInt64).toNat : Int) = x.toInt := by
  have := x.toInt_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; simp; omega
section
variable {b : bitReaderShifted} {t : Int64} {N o c s : Nat}
/-- The numbers of `restoreFromAsm`. -/
theorem parked_num (hc : c ≤ 7) (ho : o < 2 ^ 60) (hs : s < 2 ^ 60) (e : (rd b).o = (o + 2 ^ 64 - s) % 2 ^ 64) (v : (rd b).v = scont N o c)
    (ht : ∀ c : Nat, c ≤ 7 → b.value.toNat % 2 ^ (c + 1) = 2 ^ c → t.toInt = c) :
    (conv t : UInt64).toNat = c ∧ (conv b.off : Int64).toInt = (o : Int) - s ∧ (o < s → s ≤ o + 7 → (conv t + conv (-(conv b.off : Int64)) * 8 : UInt64).toNat = c + 8 * (s - o)) := by
  have v : b.value.toNat = _ := v
  have e : b.off.toNat = _ := e
  have t1 := ht c hc (by rw [v]; exact scont_low hc)
  have i : (conv b.off : Int64).toInt = (o : Int) - s := by rw [conv64_s, e]; split <;> omega
  have t2 : (conv t : UInt64).toNat = c := by have := conv_i64 (x := t) (by omega); omega
  refine ⟨t2, i, fun h1 h2 => ?_⟩
  have n : (-(conv b.off : Int64)).toInt = (s : Int) - o := by rw [Int64.toInt_neg, i, Int.bmod_eq_of_le] <;> omega
  have := conv_i64 (x := -(conv b.off : Int64)) (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_mul, t2, show UInt64.toNat 8 = 8 from rfl]; omega
theorem neg_iff {x : Int64} : (x < 0 ↔ x.toInt < 0) ∧ (x < -7 ↔ x.toInt < -7) := by
  rw [Int64.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt]; exact ⟨Iff.rfl, Iff.rfl⟩
/-- The window is read again. -/
theorem window_again {off n x : UInt64} {inn : Slice UInt8} (h1 : off.toNat + 8 ≤ inn.data.size) (hn : n.toNat < 64) (hx : loaded64 inn off x) :
    Rd.Ok (rd { «in» := inn, off := off, value := if n.toNat < 64 then x <<< UInt64.ofNat n.toNat else 0, bitsRead := conv n }) (nb inn) := by
  have hx : x.toNat = _ := hx
  have : (conv n : UInt8).toNat = n.toNat := by
    have := n.toNat_lt; simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; simp; omega
  refine Rd.Ok.of (by rw [nb_len]; show off.toNat ≤ _; omega) (by rw [this]; omega) ?_
  rw [ite_eq_left hn, shl _ _ hn, hx, this]; rfl
theorem conv8_n {n : UInt64} (hn : n.toNat < 64) : (conv n : UInt8).toNat = n.toNat := by
  have := n.toNat_lt; simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; simp; omega
end

/-! `Decompress4X`. -/
abbrev ins (br : Slice bitReaderShifted) (i : Nat) : List Nat := nb (br.data[i]!).«in»
abbrev rds (br : Slice bitReaderShifted) (i : Nat) : Rd := rd br.data[i]!
theorem bytes {s : Slice UInt8} : ∀ b ∈ nb s, b < 256 := nb_lt
theorem every_int {n : Int64} (h0 : 0 ≤ n.toInt) (h : n.toInt < 2 ^ 48) : ((n + 3) / 4).toInt = every n.toInt.toNat := by
  have e : (n + 3).toInt = n.toInt + 3 := by rw [Int64.toInt_add, show Int64.toInt 3 = 3 from rfl, Int.bmod_eq_of_le] <;> omega
  rw [Int64.toInt_div, e, show Int64.toInt 4 = 4 from rfl, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.bmod_eq_of_le (by omega) (by omega), every]; omega
theorem quarter {n : Int64} (h0 : 0 ≤ n.toInt) : (n / 4).toInt = n.toInt / 4 := by
  have := n.toInt_lt
  rw [Int64.toInt_div, show Int64.toInt 4 = 4 from rfl, Int.tdiv_eq_ediv_of_nonneg h0, Int.bmod_eq_of_le (by omega) (by omega)]
theorem dst_int {dst : Slice UInt8} (h : (dst.data.size : Int) < 281474976710656) : ((dst.len + 3) / 4).toInt = every dst.data.size := by
  have := len_int dst; rw [every_int (by omega) (by omega), this]; rfl

/-- The size in the jump table. -/
theorem jump (a b : UInt8) : ((conv a : Int64) ||| (conv b : Int64) <<< 8).toInt = a.toNat + 256 * b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have e : ((conv a : Int64) ||| (conv b : Int64) <<< 8) = Int64.ofNat (a.toNat + 256 * b.toNat) := by
    refine Int64.toBitVec_inj.1 (BitVec.eq_of_toNat_eq ?_)
    have c : ∀ x : UInt8, (conv x : Int64) = Int64.ofNat x.toNat := fun x => by
      refine Int64.toInt_inj.1 ?_; have := x.toNat_lt; rw [conv8_i, Int64.toInt_ofNat_of_lt (by omega)]
    have s : (Int64.ofNat b.toNat <<< 8).toBitVec = BitVec.ofNat 64 b.toNat <<< 8 := rfl
    rw [c, c, Int64.toBitVec_or, s]
    show (BitVec.ofNat 64 a.toNat ||| BitVec.ofNat 64 b.toNat <<< 8).toNat = (BitVec.ofNat 64 (a.toNat + 256 * b.toNat)).toNat
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm, Nat.mul_comm 256]
    rw [show 256 = 2 ^ 8 from rfl, Nat.mul_comm b.toNat, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [e, Int64.toInt_ofNat_of_lt (by omega)]; omega
theorem add_int {a b : Int64} (h0 : 0 ≤ a.toInt) (h1 : a.toInt < 2 ^ 62) (h2 : 0 ≤ b.toInt) (h3 : b.toInt < 2 ^ 62) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega
theorem next_int {i : Int64} (h0 : 0 ≤ i.toInt) (h1 : i.toInt < 2 ^ 62) : (i + 1).toInt = i.toInt + 1 := add_int h0 h1 (by decide) (by decide)
theorem twice {i : Int64} (h0 : 0 ≤ i.toInt) (h1 : i.toInt < 3) : (i * 2).toInt = 2 * i.toInt ∧ (i * 2 + 1).toInt = 2 * i.toInt + 1 := by
  have e : (i * 2).toInt = 2 * i.toInt := by rw [Int64.toInt_mul, show Int64.toInt 2 = 2 from rfl, Int.bmod_eq_of_le] <;> omega
  exact ⟨e, by rw [next_int (by omega) (by omega), e]⟩
section
variable {src a dst : Slice UInt8} {br br' : Slice bitReaderShifted} {i start : Int64}
theorem split_def (h : split4 src br i start) : (br.data.size : Int) = 4 ∧ 0 ≤ i.toInt ∧ i.toInt ≤ 3 ∧ start.toInt = from4 (nb src) i.toInt.toNat ∧ start.toInt < src.data.size ∧
    ∀ j : Nat, j < i.toInt.toNat → nb (br.data[j]!).«in» = part (nb src) j ∧ (part (nb src) j).getLastD 0 ≠ 0 ∧ within br.data[j]! (br.data[j]!).«in» ∧ started br.data[j]! (br.data[j]!).«in» :=
  ⟨by have := h.1; omega, h.2⟩
theorem split_start (h : ¬ src.len < 10) (hs : (br.data.size : Int) = Int64.toInt 4) : split4 src br 0 6 := by
  have := len_int src
  rw [Int64.lt_iff_toInt_lt, this, show Int64.toInt 10 = 10 from rfl] at h
  have z : Int64.toInt 0 = 0 := rfl
  have s : Int64.toInt 6 = 6 := rfl
  have f : Int64.toInt 4 = 4 := rfl
  exact ⟨by omega, by omega, by omega, rfl, by omega, fun j hj => absurd hj (by rw [z]; exact Nat.not_lt_zero j)⟩
/-- The next stream begins where the jump table says. -/
theorem split_next (h : split4 src br i start) (h3 : i < 3) (hl : (src.data.size : Int) < 281474976710656) (h10 : ¬ src.len < 10) :
    (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)).toInt = from4 (nb src) (i.toInt.toNat + 1) := by
  obtain ⟨-, b1, b2, b3, b4, -⟩ := split_def h
  have := len_int src
  rw [Int64.lt_iff_toInt_lt, this, show Int64.toInt 10 = 10 from rfl] at h10
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 3 = 3 from rfl] at h3
  obtain ⟨t1, t2⟩ := twice b1 h3
  have j := jump src.data[(i * 2).toInt.toNat]! src.data[(i * 2 + 1).toInt.toNat]!
  have l1 := (src.data[(i * 2).toInt.toNat]!).toNat_lt; have l2 := (src.data[(i * 2 + 1).toInt.toNat]!).toNat_lt
  rw [add_int (by omega) (by omega) (by omega) (by omega), j, b3, from4, nb_get (by omega), nb_get (by omega), t1, t2,
    show (2 * i.toInt).toNat = 2 * i.toInt.toNat by omega, show (2 * i.toInt + 1).toNat = 2 * i.toInt.toNat + 1 by omega]; omega
/-- The piece of the input is the stream. -/
theorem nb_part {s e : Nat} (hs : (a.data.size : Int) = (e : Int) - s) (he : e ≤ src.data.size) (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[s + k]!) : nb a = ((nb src).drop s).take (e - s) := by
  apply List.ext_getElem
  · rw [nb_len, List.length_take, List.length_drop, nb_len]; omega
  · intro k h1 h2
    rw [nb_len] at h1
    have := hx k h1
    rw [getElem!_pos a.data k h1, getElem!_pos src.data (s + k) (by omega)] at this
    simp [this]
theorem split_len (h : split4 src br i start) : (br.data.size : Int) = 4 ∧ 0 ≤ start.toInt ∧ start.toInt ≤ src.data.size := by
  obtain ⟨a, -, -, b, c, -⟩ := h; omega
/-- What was wrong with a stream, in the terms of `Decodes4`. -/
theorem no_part {d : Decoder} {j : Nat} (hj : j < 4) (h : (part (nb src) j).getLastD 0 = 0) : nothing4 d src dst := fun out _ q => (q.streams j hj).1 h
theorem no_size {d : Decoder} {j : Nat} (hj : j ≤ 3) (h : src.data.size ≤ from4 (nb src) j) : nothing4 d src dst := by
  intro out _ q; have a : from4 (nb src) 3 < src.data.size := Nat.lt_of_lt_of_eq q.sizes.1 nb_len; have := from4_mono (src := nb src) hj; omega
theorem not_long {d : Decoder} (h : src.len < 10) : nothing4 d src dst := by
  have := len_int src
  rw [Int64.lt_iff_toInt_lt, this, show Int64.toInt 10 = 10 from rfl] at h
  intro out _ q
  have s := q.sizes.1; rw [nb_len] at s
  have key : ∀ j, j < 4 → 0 < (part (nb src) j).length := fun j hj => (start_le ((part_within q.sizes.1 hj).lt bytes) (q.streams j hj).1).2
  have k0 := key 0 (by decide); have k1 := key 1 (by decide); have k2 := key 2 (by decide); have k3 := key 3 (by decide)
  simp only [part, List.length_take, List.length_drop] at k0 k1 k2 k3
  have z : from4 (nb src) 0 = 6 := rfl
  simp at k0 k1 k2 k3; omega
theorem split_over {d : Decoder} (h : split4 src br i start) (h3 : i < 3) (hl : (src.data.size : Int) < 281474976710656) (h10 : ¬ src.len < 10)
    (ho : src.len ≤ start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)) : nothing4 d src dst := by
  rw [Int64.le_iff_toInt_le, len_int, split_next h h3 hl h10] at ho
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 3 = 3 from rfl] at h3
  exact no_size (j := i.toInt.toNat + 1) (by omega) (by omega)
theorem part_eq (h : split4 src br i start) (h3 : i < 3) (hl : (src.data.size : Int) < 281474976710656) (h10 : ¬ src.len < 10)
    (ho : ¬ src.len ≤ start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8))
    (ha : (a.data.size : Int) = (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)).toInt - start.toInt)
    (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[start.toInt.toNat + k]!) : nb a = part (nb src) i.toInt.toNat ∧ i.toInt.toNat < 3 := by
  have n := split_next h h3 hl h10
  rw [Int64.le_iff_toInt_le, len_int, n] at ho
  rw [n] at ha
  obtain ⟨-, -, -, b, -⟩ := split_def h
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 3 = 3 from rfl] at h3
  have s : start.toInt.toNat = from4 (nb src) i.toInt.toNat := by omega
  refine ⟨?_, by omega⟩
  rw [part, ite_eq_left (by omega)]
  exact nb_part (by omega) (by omega) (by rw [← s]; exact hx)
theorem last_eq (h : split4 src br i start) (h3 : ¬ i < 3) (ha : (a.data.size : Int) = Int64.toInt src.len - start.toInt)
    (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[start.toInt.toNat + k]!) : nb a = part (nb src) 3 := by
  obtain ⟨-, -, b2, b, c, -⟩ := split_def h
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 3 = 3 from rfl] at h3
  rw [len_int] at ha
  have i3 : i.toInt.toNat = 3 := by omega
  rw [i3] at b
  have s : start.toInt.toNat = from4 (nb src) 3 := by omega
  rw [part, ite_eq_right (by decide), nb_len]
  exact nb_part (by omega) (Nat.le_refl _) (by rw [← s]; exact hx)
theorem split_bad {d : Decoder} (h : split4 src br i start) (h3 : i < 3) (hl : (src.data.size : Int) < 281474976710656) (h10 : ¬ src.len < 10)
    (ho : ¬ src.len ≤ start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8))
    (ha : (a.data.size : Int) = (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)).toInt - start.toInt)
    (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[start.toInt.toNat + k]!) (hb : bad a) : nothing4 d src dst := by
  obtain ⟨p, q⟩ := part_eq h h3 hl h10 ho ha hx
  exact no_part (j := i.toInt.toNat) (by omega) (by rw [← p]; exact hb)
theorem last_bad {d : Decoder} (h : split4 src br i start) (h3 : ¬ i < 3) (ha : (a.data.size : Int) = Int64.toInt src.len - start.toInt)
    (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[start.toInt.toNat + k]!) (hb : bad a) : nothing4 d src dst :=
  no_part (j := 3) (by decide) (by rw [← last_eq h h3 ha hx]; exact hb)
theorem split_step {b : Option bitReaderShifted} (h : split4 src br i start) (h3 : i < 3) (hl : (src.data.size : Int) < 281474976710656) (h10 : ¬ src.len < 10)
    (ho : ¬ src.len ≤ start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8))
    (ha : (a.data.size : Int) = (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)).toInt - start.toInt)
    (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[start.toInt.toNat + k]!) (hb : ((¬ b = none ∧ within (b.getD default) a) ∧ started (b.getD default) a) ∧ ¬ bad a)
    (hs : br'.data.size = br.data.size) (hr : ∀ k : Nat, br'.data[k]! = if k = i.toInt.toNat then b.getD default else br.data[k]!) :
    split4 src br' (i + 1) (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)) := by
  obtain ⟨p, q⟩ := part_eq h h3 hl h10 ho ha hx
  have n := split_next h h3 hl h10
  rw [Int64.le_iff_toInt_le, len_int] at ho
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := split_def h
  have e := next_int b1 (by omega)
  have e' : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
  refine ⟨by omega, by omega, by omega, by rw [n, e'], by omega, fun j hj => ?_⟩
  rw [e'] at hj; rw [hr]
  by_cases z : j = i.toInt.toNat
  · rw [ite_eq_left z, z]
    obtain ⟨⟨⟨-, w⟩, s⟩, nb'⟩ := hb
    have w1 := w.1
    exact ⟨by rw [w1]; exact p, by rw [← p]; exact nb', by rw [w1]; exact w, by rw [w1]; exact s⟩
  · rw [ite_eq_right z]; exact b5 j (by omega)
theorem split_all {b : Option bitReaderShifted} (h : split4 src br i start) (h3 : ¬ i < 3) (ha : (a.data.size : Int) = Int64.toInt src.len - start.toInt)
    (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[start.toInt.toNat + k]!) (hb : ((¬ b = none ∧ within (b.getD default) a) ∧ started (b.getD default) a) ∧ ¬ bad a)
    (hs : br'.data.size = br.data.size) (hr : ∀ k : Nat, br'.data[k]! = if k = (Int64.toInt 3).toNat then b.getD default else br.data[k]!) :
    br'.data.size = 4 ∧ Split (nb src) ∧ ∀ j : Nat, j < 4 → nb (br'.data[j]!).«in» = part (nb src) j ∧ within br'.data[j]! (br'.data[j]!).«in» ∧ started br'.data[j]! (br'.data[j]!).«in» := by
  have p := last_eq h h3 ha hx
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := split_def h
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 3 = 3 from rfl] at h3
  have i3 : i.toInt.toNat = 3 := by omega
  rw [i3] at b3 b5
  have t : (Int64.toInt 3).toNat = 3 := rfl
  have all : ∀ j : Nat, j < 4 → nb (br'.data[j]!).«in» = part (nb src) j ∧ (part (nb src) j).getLastD 0 ≠ 0 ∧ within br'.data[j]! (br'.data[j]!).«in» ∧ started br'.data[j]! (br'.data[j]!).«in» := by
    intro j hj
    rw [hr, t]
    by_cases z : j = 3
    · rw [ite_eq_left z, z]
      obtain ⟨⟨⟨-, w⟩, s⟩, nb'⟩ := hb
      have w1 := w.1
      exact ⟨by rw [w1]; exact p, by rw [← p]; exact nb', by rw [w1]; exact w, by rw [w1]; exact s⟩
    · rw [ite_eq_right z]; exact b5 j (by omega)
  exact ⟨by omega, ⟨by rw [nb_len]; omega, fun j hj => (all j hj).2.1⟩, fun j hj => ⟨(all j hj).1, (all j hj).2.2.1, (all j hj).2.2.2⟩⟩
end

section
variable {src dst dst' : Slice UInt8} {br br' brA : Slice bitReaderShifted} {i ev base remain decoded offset limit k : Int64} {d : Decoder} {left' : UInt64}
theorem prepared_def (h : prepared4 src br i) : (br.data.size : Int) = 4 ∧ 0 ≤ i.toInt ∧ i.toInt ≤ 4 ∧ Split (nb src) ∧ ∀ j : Nat, j < 4 → nb (br.data[j]!).«in» = part (nb src) j ∧ within br.data[j]! (br.data[j]!).«in» ∧
    (rd br.data[j]!).at = Zstd.Huff.start (part (nb src) j) ∧ (i.toInt.toNat ≤ j → 8 ≤ (br.data[j]!).off.toNat ∧ started br.data[j]! (br.data[j]!).«in») ∧ (j < i.toInt.toNat → full br.data[j]! (br.data[j]!).«in») :=
  ⟨by have := h.1; omega, h.2⟩
/-- Before `prepareForAsm`. -/
theorem prepared_start (h : br.data.size = 4 ∧ Split (nb src) ∧ ∀ j : Nat, j < 4 → nb (br.data[j]!).«in» = part (nb src) j ∧ within br.data[j]! (br.data[j]!).«in» ∧ started br.data[j]! (br.data[j]!).«in»)
    (h8 : ∀ j, j < 4 → 8 ≤ (br.data[j]!).off.toNat) : prepared4 src br 0 := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨a, by decide, by decide, b, fun j hj => ?_⟩
  obtain ⟨c1, c2, c3⟩ := c j hj
  refine ⟨c1, c2, ?_, fun _ => ⟨h8 j hj, c3⟩, fun q => absurd q (Nat.not_lt_zero j)⟩
  have := c3.1; rw [← c1]; exact this
theorem prepared_at (h : prepared4 src br i) (hi : i < br.len) : within br.data[i.toInt.toNat]! (br.data[i.toInt.toNat]!).«in» ∧ (8 : Int) ≤ (br.data[i.toInt.toNat]!).off.toNat ∧
    ((br.data[i.toInt.toNat]!).bitsRead.toNat : Int) ≤ 8 ∧ inside (br.data[i.toInt.toNat]!).off 8 (br.data[i.toInt.toNat]!).«in» := by
  obtain ⟨a, b, c, _, e⟩ := prepared_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  obtain ⟨_, e2, _, e4, _⟩ := e i.toInt.toNat (by omega)
  obtain ⟨f1, f2⟩ := e4 (Nat.le_refl _)
  obtain ⟨g1, g2, g3⟩ := ready e2 f2 (by omega)
  exact ⟨e2, by omega, g2, g3⟩
theorem prepared_step {b : Option bitReaderShifted} (h : prepared4 src br i) (hi : i < br.len) (e1 : eq (b.getD default).«in» (br.data[i.toInt.toNat]!).«in») (e2 : full (b.getD default) (b.getD default).«in»)
    (e3 : same br.data[i.toInt.toNat]! (b.getD default)) (hs : br'.data.size = br.data.size) (hr : ∀ k : Nat, br'.data[k]! = if k = i.toInt.toNat then b.getD default else br.data[k]!) :
    prepared4 src br' (i + 1) := by
  obtain ⟨a, b0, c, s, e⟩ := prepared_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  have n := next_int b0 (by omega)
  refine ⟨by omega, by omega, by omega, s, fun j hj => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := e j hj
  rw [hr]
  by_cases z : j = i.toInt.toNat
  · rw [ite_eq_left z]
    subst z
    refine ⟨by rw [show (b.getD default).«in» = _ from e1]; exact p1, ⟨rfl, e2.2.toOk⟩, ?_, fun q => by omega, fun _ => e2⟩
    exact Eq.trans (Eq.symm e3) p3
  · rw [ite_eq_right z]; exact ⟨p1, p2, p3, fun q => p4 (by omega), fun q => p5 (by omega)⟩
/-- What the assembly asks for. -/
theorem asked_of {n : Int64} (h : prepared4 src br i) (hi : ¬ i < br.len) (hd : (dst.data.size : Int) < 281474976710656) (hn : 2 ≤ n.toInt ∧ n.toInt ≤ 100) (hl : 0 < (dst.len + 3) / 4 - n - 2) :
    asked4 br dst ((dst.len + 3) / 4) ((dst.len + 3) / 4 - n - 2) src ∧ ((dst.len + 3) / 4 - n - 2).toInt.toNat < every dst.data.size ∧ 3 * every dst.data.size + ((dst.len + 3) / 4 - n - 2).toInt.toNat < dst.data.size := by
  obtain ⟨a, b0, c, s, e⟩ := prepared_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  have ev := dst_int hd
  have l : ((dst.len + 3) / 4 - n - 2).toInt = every dst.data.size - n.toInt - 2 := by
    have := every dst.data.size
    have b : every dst.data.size ≤ dst.data.size + 1 := by rw [every]; omega
    rw [Int64.toInt_sub, Int64.toInt_sub, ev, show Int64.toInt 2 = 2 from rfl, Int.bmod_eq_of_le (n := (every dst.data.size : Int) - n.toInt), Int.bmod_eq_of_le] <;> omega
  rw [Int64.lt_iff_toInt_lt, l, show Int64.toInt 0 = 0 from rfl] at hl
  have r : 4 * every dst.data.size ≤ dst.data.size + 3 := by rw [every]; omega
  refine ⟨⟨by omega, by omega, by omega, fun j hj => ?_, ?_⟩, by omega, by omega⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := e j hj
    refine ⟨?_, (p5 (by omega)).2⟩
    show Within (nb src) (nb (br.data[j]!).«in») _
    rw [p1]; exact part_within s.1 hj
  · rw [ev]; omega
theorem same_size {a b : Slice UInt8} (h : (a.data.size : Int) = Int64.toInt b.len) : a.data.size = b.data.size := by rw [len_int] at h; omega
theorem mid_def (h : mid4 d src br dst ev base decoded i) : (br.data.size : Int) = 4 ∧ ev.toInt = every dst.data.size ∧ 0 ≤ i.toInt ∧ 0 ≤ base.toInt ∧ decoded.toInt = 4 * base.toInt ∧
    Mid (tb d) (nb src) (ins br) (rds br) (nb dst) base.toInt.toNat i.toInt.toNat := ⟨by have := h.1; omega, h.2⟩
theorem mid_start {n : Int64} {dst1 : Slice UInt8} (h : prepared4 src br i) (hi : ¬ i < br.len) (hd : (dst.data.size : Int) < 281474976710656) (hn : 2 ≤ n.toInt ∧ n.toInt ≤ 100)
    (hl : 0 < (dst.len + 3) / 4 - n - 2) (l : looped4 d br br' dst dst1 ((dst.len + 3) / 4) ((dst.len + 3) / 4 - n - 2) src k) :
    (br'.data.size : Int) = 4 ∧ dst1.data.size = dst.data.size ∧ mid4 d src br' dst1 ((dst.len + 3) / 4) (k / 4) k 0 := by
  obtain ⟨-, r1, r2⟩ := asked_of h hi hd hn hl
  obtain ⟨-, b0, c, s, e⟩ := prepared_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  obtain ⟨l1, l2, m, l3, l4⟩ := l
  have l4 : Looped4 (tb d) (nb src) (rds br) (rds br') (nb dst) (nb dst1) ((dst.len + 3) / 4).toInt.toNat ((dst.len + 3) / 4 - n - 2).toInt.toNat (from4 (nb src)) m := l4
  have sz := l4.size.2; rw [nb_len, nb_len] at sz
  have ev := dst_int hd
  have q := quarter (n := k) (by omega)
  have b4 : (br.data.size : Int) = 4 := (prepared_def h).1
  refine ⟨by omega, sz, l1, by rw [ev, sz], Int.le_refl 0, by omega, by omega, ?_⟩
  show Mid (tb d) (nb src) (ins br') (rds br') (nb dst1) (k / 4).toInt.toNat 0
  rw [show (k / 4).toInt.toNat = m by omega]
  rw [ev, Int.toNat_natCast] at l4
  refine Mid.start (r0 := rds br) (dst0 := nb dst) (limit := ((dst.len + 3) / 4 - n - 2).toInt.toNat) s (fun j hj => ?_) (fun j hj => ?_) (by rw [nb_len]; exact ⟨r1, r2⟩) (by rw [nb_len]; exact l4)
  · obtain ⟨p1, -⟩ := e j hj; show nb (br'.data[j]!).«in» = _; rw [l2 j hj]; exact p1
  · obtain ⟨p1, p2, p3, p4, p5⟩ := e j hj
    refine ⟨?_, p3⟩; show (rd br.data[j]!).Full (nb (br'.data[j]!).«in»); rw [l2 j hj]; exact (p5 (by omega)).2
theorem mid_pre (h : mid4 d src br dst ev base decoded i) (hi : i < br.len) (hl : (src.data.size : Int) < 281474976710656) :
    ((br.data[i.toInt.toNat]!).off.toNat : Int) < 1152921504606846976 ∨ (9223372036854775808 : Int) ≤ (br.data[i.toInt.toNat]!).off.toNat := by
  obtain ⟨a, b, c, e, f, g⟩ := mid_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  obtain ⟨o, c, q1, q2, q3, q4, q5⟩ := g.parked i.toInt.toNat (Nat.le_refl _) (by omega)
  have q4 : (br.data[i.toInt.toNat]!).off.toNat = _ := q4
  have w := (part_within g.split.1 (show i.toInt.toNat < 4 by omega)).1
  rw [nb_len] at q1 w; omega
theorem others {b : Option bitReaderShifted} (hr : ∀ k : Nat, br'.data[k]! = if k = i.toInt.toNat then b.getD default else br.data[k]!) (j : Nat) (hj : j ≠ i.toInt.toNat) :
    ins br' j = ins br j ∧ rds br' j = rds br j := by
  show nb (br'.data[j]!).«in» = nb (br.data[j]!).«in» ∧ rd br'.data[j]! = rd br.data[j]!
  rw [hr, ite_eq_right hj]; exact ⟨rfl, rfl⟩
theorem own {b : Option bitReaderShifted} (hr : ∀ k : Nat, br'.data[k]! = if k = i.toInt.toNat then b.getD default else br.data[k]!) : br'.data[i.toInt.toNat]! = b.getD default := by
  rw [hr, ite_eq_left rfl]
theorem mid_step {b : Option bitReaderShifted} (hv : valid d) (hP : codes d) (h : mid4 d src br dst ev base decoded i) (hi : i < br.len) (hl : (src.data.size : Int) < 281474976710656)
    (e1 : eq (b.getD default).«in» (br.data[i.toInt.toNat]!).«in») (e2 : back br.data[i.toInt.toNat]! (b.getD default)) (hs : br'.data.size = br.data.size)
    (hr : ∀ k : Nat, br'.data[k]! = if k = i.toInt.toNat then b.getD default else br.data[k]!) : mid4 d src br' dst ev base decoded (i + 1) := by
  obtain ⟨a, b1, c, e, f, g⟩ := mid_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  have n := next_int c (by omega)
  refine ⟨by omega, b1, by omega, e, f, ?_⟩
  have m := (g.restore (r' := rds br') hv.1 hP bytes (by rw [nb_len]; omega) (show i.toInt.toNat < 4 by omega)).1
    (by show Back (nb (br.data[i.toInt.toNat]!).«in») (rd br.data[i.toInt.toNat]!) (rd br'.data[i.toInt.toNat]!); rw [own hr]; exact e2) (fun j hj => (others hr j hj).2)
  have same : ∀ j, ins br' j = ins br j := fun j => by
    by_cases z : j = i.toInt.toNat
    · subst z; show nb (br'.data[i.toInt.toNat]!).«in» = nb (br.data[i.toInt.toNat]!).«in»; rw [own hr, show (b.getD default).«in» = _ from e1]
    · exact (others hr j z).1
  show Mid (tb d) (nb src) (ins br') (rds br') (nb dst) base.toInt.toNat (i + 1).toInt.toNat
  rw [funext same, show (i + 1).toInt.toNat = i.toInt.toNat + 1 by omega]; exact m
theorem mid_gone {dst0 : Slice UInt8} (hv : valid d) (hP : codes d) (h : mid4 d src br dst ev base decoded i) (hi : i < br.len) (hl : (src.data.size : Int) < 281474976710656)
    (hz : (dst.data.size : Int) = Int64.toInt dst0.len) (e2 : gone br.data[i.toInt.toNat]!) : nothing4 d src dst0 := by
  obtain ⟨a, b1, c, e, f, g⟩ := mid_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  have m := (g.restore (r' := rds br) hv.1 hP bytes (by rw [nb_len]; omega) (show i.toInt.toNat < 4 by omega)).2 e2
  rw [nb_len, same_size hz] at m; exact m

theorem outer_def (h : outer4 d src br dst ev base remain decoded i) : (br.data.size : Int) = 4 ∧ ev.toInt = every dst.data.size ∧ 0 ≤ i.toInt ∧ i.toInt ≤ 4 ∧ 0 ≤ base.toInt ∧ remain.toInt = ev.toInt - base.toInt ∧
    decoded.toInt = (min (every dst.data.size * i.toInt.toNat) dst.data.size + base.toInt.toNat * (4 - i.toInt.toNat) : Nat) ∧ Outer (tb d) (nb src) (ins br) (rds br) (nb dst) base.toInt.toNat i.toInt.toNat :=
  ⟨by have := h.1; omega, h.2⟩
theorem outer_mid (h : mid4 d src br dst ev (k / 4) k i) (hi : ¬ i < br.len) (hk : (dst.data.size : Int) < 281474976710656) : outer4 d src br dst ev (k / 4) (ev - k / 4) k 0 := by
  obtain ⟨a, b1, c, e, f, g⟩ := mid_def h
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq] at hi
  have r := g.room; rw [nb_len] at r
  refine ⟨h.1, b1, Int.le_refl 0, by decide, e, by rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega, ?_, ?_⟩
  · rw [show (Int64.toInt 0).toNat = 0 from rfl, Nat.mul_zero, Nat.zero_min]; omega
  · refine Mid.done ⟨g.split, g.room, g.long, g.parts, g.out, fun j _ h4 => g.ready j (by omega) h4, fun j h4 hj => by omega⟩
theorem outer_start (h : br.data.size = 4 ∧ Split (nb src) ∧ ∀ j : Nat, j < 4 → nb (br.data[j]!).«in» = part (nb src) j ∧ within br.data[j]! (br.data[j]!).«in» ∧ started br.data[j]! (br.data[j]!).«in»)
    (hk : (dst.data.size : Int) < 281474976710656) : outer4 d src br dst ((dst.len + 3) / 4) 0 ((dst.len + 3) / 4 - 0 / 4) 0 0 := by
  obtain ⟨a, b, c⟩ := h
  have ev := dst_int hk
  have b2 : every dst.data.size ≤ dst.data.size + 1 := by rw [every]; omega
  refine ⟨a, ev, Int.le_refl 0, by decide, Int.le_refl 0, ?_, ?_, ?_⟩
  · rw [show (0 / 4 : Int64) = 0 from rfl, Int64.toInt_sub, show Int64.toInt 0 = 0 from rfl, Int.bmod_eq_of_le] <;> omega
  · rw [show Int64.toInt 0 = 0 from rfl]; simp
  · refine Outer.start b fun j hj => ?_
    obtain ⟨c1, c2, c3⟩ := c j hj
    exact ⟨c1, c2.2, by have := c3.1; rw [show (rds br j).at = _ from this]; exact congrArg _ c1⟩
theorem outer_whole {dst0 : Slice UInt8} (h : outer4 d src br dst ev base remain decoded i) (hi : ¬ i < 4) (hz : (dst.data.size : Int) = Int64.toInt dst0.len) :
    decodes4 d src dst ∧ dst0.len = decoded := by
  obtain ⟨a, b1, c, e, f, g, l, o⟩ := outer_def h
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 4 = 4 from rfl] at hi
  have i4 : i.toInt.toNat = 4 := by omega
  rw [i4] at o l
  have := len_int dst0
  have q : dst.data.size ≤ every dst.data.size * 4 := by rw [every]; omega
  exact ⟨o.whole, Int64.toInt_inj.1 (by omega)⟩

theorem inner_def (h : inner4 d src br dst ev base i offset left') : (br.data.size : Int) = 4 ∧ ev.toInt = every dst.data.size ∧ 0 ≤ i.toInt ∧ i.toInt < 4 ∧ 0 ≤ base.toInt ∧ ∃ m : Nat,
    offset.toInt + base.toInt = (every dst.data.size * i.toInt.toNat + m : Nat) ∧ Inner (tb d) (nb src) (ins br) (rds br) (nb dst) base.toInt.toNat i.toInt.toNat m left'.toNat := ⟨by have := h.1; omega, h.2⟩
theorem size_mul (h : 0 ≤ i.toInt ∧ i.toInt < 4) (hk : (dst.data.size : Int) < 281474976710656) (he : ev.toInt = every dst.data.size) :
    (ev * i).toInt = (every dst.data.size * i.toInt.toNat : Nat) ∧ every dst.data.size * i.toInt.toNat ≤ 3 * every dst.data.size ∧ every dst.data.size ≤ dst.data.size + 1 := by
  have m := mul_le (a := every dst.data.size) (show i.toInt.toNat < 4 by omega)
  have b : every dst.data.size ≤ dst.data.size + 1 := by rw [every]; omega
  have e : (every dst.data.size : Int) * i.toInt = (every dst.data.size * i.toInt.toNat : Nat) := by
    rw [Int.natCast_mul]; congr 1; omega
  refine ⟨?_, m, b⟩
  rw [Int64.toInt_mul, he, e, Int.bmod_eq_of_le] <;> omega
theorem inner_start (h : outer4 d src br dst ev base remain decoded i) (hi : i < 4) (hk : (dst.data.size : Int) < 281474976710656) (hn : (src.data.size : Int) < 281474976710656) (hl : left br.data[i.toInt.toNat]! left') :
    inner4 d src br dst ev base i (ev * i) left' := by
  obtain ⟨a, b1, c, e, f, g, l, o⟩ := outer_def h
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 4 = 4 from rfl] at hi
  have n := o.enter (show i.toInt.toNat < 4 by omega)
  have ready := n.going
  have s := (size_mul ⟨c, by omega⟩ hk b1).1
  refine ⟨h.1, b1, c, by omega, f, base.toInt.toNat, by omega, ?_⟩
  have e : left'.toNat = (rds br i.toInt.toNat).at := by
    have k1 := n.len; have k2 := n.size.2.2; rw [share, nb_len] at k2
    cases ready with
    | good s ok at' l ho =>
      have x1 := ok.bits; have x2 := ok.off; have w := (part_within n.split.1 (show i.toInt.toNat < 4 by omega)).1
      rw [nb_len] at w
      refine left_at hl x1 ?_
      have x2 : (br.data[i.toInt.toNat]!).off.toNat ≤ (part (nb src) i.toInt.toNat).length := x2
      omega
    | over h0 l =>
      exfalso
      have h0 : (br.data[i.toInt.toNat]!).off.toNat = 0 := h0
      have l : 2 ^ 64 ≤ 8 * (br.data[i.toInt.toNat]!).off.toNat + 64 - (br.data[i.toInt.toNat]!).bitsRead.toNat + 11 * _ := l
      omega
  show Inner _ _ _ _ _ _ _ _ left'.toNat
  rw [e]; exact n
theorem min_int (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = _
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega
/-- Where stream `i` ends in the output. -/
theorem ends_def {dst0 : Slice UInt8} (h : outer4 d src br dst0 ev base remain decoded i) (hi : i < 4) (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst0.data.size : Int) = Int64.toInt dst.len) :
    (min (ev * i + remain) (dst0.len - base)).toInt + base.toInt = min (every dst.data.size * i.toInt.toNat + every dst.data.size : Nat) dst.data.size := by
  obtain ⟨a, b1, c, e, f, g, l, o⟩ := outer_def h
  rw [Int64.lt_iff_toInt_lt, show Int64.toInt 4 = 4 from rfl] at hi
  have z := same_size hz
  have r := o.room.1; rw [nb_len, z] at r
  rw [z] at b1
  obtain ⟨s1, s2, s3⟩ := size_mul (i := i) (dst := dst) ⟨c, by omega⟩ hk b1
  have r1 : (ev * i + remain).toInt = (ev * i).toInt + remain.toInt := add_int (by omega) (by omega) (by omega) (by omega)
  have r2 : (dst0.len - base).toInt = dst.data.size - base.toInt := by
    rw [Int64.toInt_sub, len_int, z, Int.bmod_eq_of_le] <;> omega
  rw [min_int, r1, r2, s1, g, b1]; omega
theorem inner_pos (h : inner4 d src br dst ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) :
    ∃ m : Nat, 0 ≤ offset.toInt ∧ 0 ≤ base.toInt ∧ i.toInt.toNat < 4 ∧ base.toInt ≤ every dst.data.size ∧ every dst.data.size ≤ dst.data.size + 1 ∧ every dst.data.size * i.toInt.toNat ≤ 3 * every dst.data.size ∧
      offset.toInt + base.toInt = (every dst.data.size * i.toInt.toNat + m : Nat) ∧ base.toInt ≤ m ∧ m ≤ share dst.data.size i.toInt.toNat ∧
      Inner (tb d) (nb src) (ins br) (rds br) (nb dst) base.toInt.toNat i.toInt.toNat m left'.toNat := by
  obtain ⟨a, b1, c, e, f, m, l, o⟩ := inner_def h
  have r := o.room.1; have s := o.size; rw [nb_len] at r s
  obtain ⟨s1, s2, s3⟩ := size_mul (i := i) (dst := dst) ⟨c, by omega⟩ hk b1
  exact ⟨m, by omega, f, by omega, by omega, s3, s2, l, by omega, s.2.2, o⟩
theorem inner_fill (h : inner4 d src br dst ev base i offset left') : within br.data[i.toInt.toNat]! (br.data[i.toInt.toNat]!).«in» ∨ ((br.data[i.toInt.toNat]!).off.toNat : Int) = 0 := by
  obtain ⟨a, b1, c, e, f, m, l, o⟩ := inner_def h
  cases o.going with
  | good s ok =>
    refine .inl ⟨rfl, ?_⟩
    have s : nb (br.data[i.toInt.toNat]!).«in» = _ := s
    show Rd.Ok _ (nb (br.data[i.toInt.toNat]!).«in»); rw [s]; exact ok
  | over h => right; have h : (br.data[i.toInt.toNat]!).off.toNat = 0 := h; omega
section
variable {dst0 dst1 : Slice UInt8} {br0 : Slice bitReaderShifted}
theorem inner_over (o : outer4 d src br0 dst0 ev base remain decoded i) (hi : i < 4) (hz0 : (dst0.data.size : Int) = Int64.toInt dst.len)
    (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len) (h0 : 0 < left')
    (he : min (ev * i + remain) (dst0.len - base) ≤ offset) : nothing4 d src dst := by
  have e := ends_def o hi hk hz0
  have z := same_size hz
  obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8, a9, n⟩ := inner_pos h (by omega)
  rw [Int64.le_iff_toInt_le] at he
  rw [z] at a7
  have := n.full ((small64 (k := 0) (by decide)).1 h0) (by rw [nb_len, z, share]; omega)
  rw [nb_len, z] at this; exact this
theorem left_zero (h : ¬ 0 < left') : left'.toNat = 0 := by
  have : ¬ 0 < left'.toNat := fun q => h ((small64 (k := 0) (by decide)).2 q)
  omega
theorem inner_short (hv : valid d) (o : outer4 d src br0 dst0 ev base remain decoded i) (hi : i < 4) (hz0 : (dst0.data.size : Int) = Int64.toInt dst.len)
    (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len) (h0 : ¬ 0 < left')
    (he : ¬ offset = min (ev * i + remain) (dst0.len - base)) : nothing4 d src dst := by
  have e := ends_def o hi hk hz0
  have z := same_size hz
  obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8, a9, n⟩ := inner_pos h (by omega)
  have he : offset.toInt ≠ (min (ev * i + remain) (dst0.len - base)).toInt := fun q => he (Int64.toInt_inj.1 q)
  rw [z] at a7
  rw [left_zero h0] at n
  have := n.short hv.1 (by rw [nb_len]; omega) (by rw [nb_len, z, share]; omega)
  rw [nb_len, z] at this; exact this
theorem inner_closed (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len) (h0 : ¬ 0 < left') : done' br.data[i.toInt.toNat]! := by
  have z := same_size hz
  obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8, a9, n⟩ := inner_pos h (by omega)
  rw [left_zero h0] at n
  obtain ⟨-, p, q⟩ := n.going.done (by rw [n.len]; rw [share] at a9; omega)
  have p : (br.data[i.toInt.toNat]!).off.toNat = 0 := p
  have q : (br.data[i.toInt.toNat]!).bitsRead.toNat = 64 := q
  exact ⟨by rw [p, q], by omega⟩
theorem inner_leave {b : Option bitReaderShifted} (o : outer4 d src br0 dst0 ev base remain decoded i) (hi : i < 4) (hz0 : (dst0.data.size : Int) = Int64.toInt dst.len)
    (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len) (h0 : ¬ 0 < left')
    (he : offset = min (ev * i + remain) (dst0.len - base)) (hs : br'.data.size = br.data.size) (hr : ∀ k : Nat, br'.data[k]! = if k = i.toInt.toNat then b.getD default else br.data[k]!) :
    outer4 d src br' dst1 ev base remain (decoded + (offset - ev * i)) (i + 1) := by
  have e := ends_def o hi hk hz0
  have z := same_size hz; have z0 := same_size hz0
  obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8, a9, n⟩ := inner_pos h (by omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, -⟩ := outer_def o
  obtain ⟨b0, b1, -⟩ := inner_def h
  rw [← he] at e
  rw [z] at a7 a9 a4 a5 a6 b1
  rw [z0] at c6 c1
  have s := (size_mul (i := i) (dst := dst) ⟨c2, by omega⟩ hk b1).1
  rw [left_zero h0] at n
  have hm : m = share dst.data.size i.toInt.toNat := by rw [share]; omega
  have hf : every dst.data.size * i.toInt.toNat ≤ dst.data.size := by omega
  have q := next_int c2 (by omega)
  have q' : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
  refine ⟨by omega, by rw [b1, z], by omega, by omega, a2, c5, ?_, ?_⟩
  · have d1 : (offset - ev * i).toInt = m - base.toInt := by rw [Int64.toInt_sub, s, Int.bmod_eq_of_le] <;> omega
    have u : base.toInt.toNat * (4 - i.toInt.toNat) = base.toInt.toNat * (4 - (i.toInt.toNat + 1)) + base.toInt.toNat := by
      rw [show 4 - i.toInt.toNat = 4 - (i.toInt.toNat + 1) + 1 by omega, Nat.mul_succ]
    have v : base.toInt.toNat * (4 - (i.toInt.toNat + 1)) ≤ 3 * base.toInt.toNat := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have w : decoded.toInt = (every dst.data.size * i.toInt.toNat + (base.toInt.toNat * (4 - (i.toInt.toNat + 1)) + base.toInt.toNat) : Nat) := by rw [c6, Nat.min_eq_left hf, u]
    rw [share] at hm
    rw [add_int (by omega) (by omega) (by omega) (by omega), d1, w, q', z, Nat.mul_succ]
    generalize base.toInt.toNat * (4 - (i.toInt.toNat + 1)) = t at *
    omega
  · show Outer (tb d) (nb src) (ins br') (rds br') (nb dst1) base.toInt.toNat (i + 1).toInt.toNat
    rw [q']
    exact n.leave (by rw [nb_len]; omega) (by rw [nb_len, z]; exact hm) (by rw [nb_len, z]; exact hf) (others hr)
theorem inner_at (o : outer4 d src br0 dst0 ev base remain decoded i) (hi : i < 4) (hz0 : (dst0.data.size : Int) = Int64.toInt dst.len)
    (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len)
    (he : ¬ min (ev * i + remain) (dst0.len - base) ≤ offset) : 0 ≤ (base + offset).toInt ∧ (base + offset).toInt < dst1.data.size ∧ offset.toInt < dst1.data.size ∧ (offset + 1).toInt = offset.toInt + 1 ∧
      ∃ m : Nat, (base + offset).toInt.toNat = every dst1.data.size * i.toInt.toNat + m ∧ offset.toInt + base.toInt = (every dst1.data.size * i.toInt.toNat + m : Nat) ∧ m < share dst1.data.size i.toInt.toNat ∧
      Inner (tb d) (nb src) (ins br) (rds br) (nb dst1) base.toInt.toNat i.toInt.toNat m left'.toNat := by
  have e := ends_def o hi hk hz0
  have z := same_size hz
  obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8, a9, n⟩ := inner_pos h (by omega)
  rw [Int64.le_iff_toInt_le] at he
  rw [z] at a4 a5 a6 a7 a9 ⊢
  have t : (base + offset).toInt = base.toInt + offset.toInt := add_int (by omega) (by omega) (by omega) (by omega)
  exact ⟨by omega, by omega, by omega, next_int a1 (by omega), m, by omega, a7, by rw [share]; omega, n⟩
theorem inner_less {m : Nat} (o : outer4 d src br0 dst0 ev base remain decoded i) (hi : i < 4) (hz0 : (dst0.data.size : Int) = Int64.toInt dst.len)
    (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len)
    (he : ¬ min (ev * i + remain) (dst0.len - base) ≤ offset) (hs : dst'.data.size = dst1.data.size) (hm : (dst1.data.size - offset.toInt).toNat = m) : (dst'.data.size - (offset + 1).toInt).toNat < m := by
  obtain ⟨a, b, c, e, -⟩ := inner_at o hi hz0 h hk hz he
  omega
/-- One symbol. -/
theorem inner_push {b1 b2 : Option bitReaderShifted} {x : UInt16} {y : Int64} (hv : valid d) (o : outer4 d src br0 dst0 ev base remain decoded i) (hi : i < 4) (hz0 : (dst0.data.size : Int) = Int64.toInt dst.len)
    (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len) (h0 : 0 < left')
    (he : ¬ min (ev * i + remain) (dst0.len - base) ≤ offset)
    (e : eq (b1.getD default).«in» (br.data[i.toInt.toNat]!).«in») (hf : ((b1.getD default).off.toNat : Int) = 0 ∨ ((b1.getD default).bitsRead.toNat : Int) ≤ 32)
    (f0 : ((br.data[i.toInt.toNat]!).off.toNat : Int) = 0 → eqr (b1.getD default) br.data[i.toInt.toNat]!)
    (f1 : within br.data[i.toInt.toNat]! (br.data[i.toInt.toNat]!).«in» → within (b1.getD default) (b1.getD default).«in» ∧ same br.data[i.toInt.toNat]! (b1.getD default))
    (s1 : brA.data.size = br.data.size) (r1 : ∀ k : Nat, brA.data[k]! = if k = i.toInt.toNat then b1.getD default else br.data[k]!)
    (hx : peeked (brA.data[i.toInt.toNat]!).value d.actualTableLog x) (hy : y.toInt = Int64.toInt 0 + (conv (x &&& 2047) : Int64).toInt)
    (ha : advanced brA.data[i.toInt.toNat]! (b2.getD default) (conv d.dt.single.data[y.toInt.toNat]!.entry))
    (s2 : br'.data.size = brA.data.size) (r2 : ∀ k : Nat, br'.data[k]! = if k = i.toInt.toNat then b2.getD default else brA.data[k]!)
    (hs : dst'.data.size = dst1.data.size)
    (hp : ∀ k : Nat, dst'.data[k]! = if k = (base + offset).toInt.toNat then conv (d.dt.single.data[y.toInt.toNat]!.entry >>> 8) else dst1.data[k]!) :
    inner4 d src br' dst' ev base i (offset + 1) (left' - conv (conv d.dt.single.data[y.toInt.toNat]!.entry : UInt8)) := by
  obtain ⟨p1, p2, p3, p4, m, p5, p6, p7, n⟩ := inner_at o hi hz0 h hk hz he
  obtain ⟨b0, b1', c2, c3, c4, -⟩ := inner_def h
  have z := same_size hz
  have ey : y = (conv (x &&& 2047) : Int64) := Int64.toInt_inj.1 (by rw [hy, show Int64.toInt 0 = 0 from rfl]; omega)
  subst ey
  rw [own r1] at hx ha
  have g := turn hv (filled (T := tb d) (S := part (nb src) i.toInt.toNat) n.going e f0 f1) h0 (by rw [n.len]; rw [share] at p7; omega) hf hx ha
  refine ⟨by omega, by rw [hs]; exact b1', c2, c3, c4, m + 1, by rw [hs]; omega, ?_⟩
  refine n.push (by rw [nb_len]; exact p7) (fun j hj => ⟨(others r2 j hj).1.trans (others r1 j hj).1, (others r2 j hj).2.trans (others r1 j hj).2⟩) (by rw [nb_len, nb_len, hs]) (fun y' => ?_) ?_
    (x := (conv (d.dt.single.data[(conv (x &&& 2047) : Int64).toInt.toNat]!.entry >>> 8) : UInt8).toNat)
  · rw [nb_len]
    by_cases q : y' < dst1.data.size
    · rw [nb_get (by omega), hp, p5]; split
      · rfl
      · rw [nb_get q]
    · have o1 : ∀ s : Slice UInt8, ¬ y' < s.data.size → (nb s).getD y' 0 = 0 := fun s h => by simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt h]
      rw [o1 _ (by omega), o1 _ q, ite_eq_right (by omega)]
  · show Going (tb d) (part (nb src) i.toInt.toNat) (nb (br'.data[i.toInt.toNat]!).«in») (rd br'.data[i.toInt.toNat]!) _ _
    rw [own r2]; exact g
end
/-- The indices of the jump table. -/
theorem index3 {start : Int64} (h : split4 src br i start) (h3 : i < 3) (h10 : ¬ src.len < 10) : 0 ≤ (i * 2).toInt ∧ (i * 2).toInt < src.data.size ∧ 0 ≤ (i * 2 + 1).toInt ∧ (i * 2 + 1).toInt < src.data.size ∧ 0 ≤ (i + 1).toInt ∧
    (i + 1).toInt ≤ Int64.toInt 3 ∧ i.toInt < br.data.size ∧ (Int64.toInt 3 - (i + 1).toInt).toNat < (Int64.toInt 3 - i.toInt).toNat := by
  obtain ⟨b0, b1, -⟩ := split_def h
  have t3 : Int64.toInt 3 = 3 := rfl
  rw [Int64.lt_iff_toInt_lt, len_int, show Int64.toInt 10 = 10 from rfl] at h10
  rw [Int64.lt_iff_toInt_lt, t3] at h3
  obtain ⟨t1, t2⟩ := twice b1 h3
  have := next_int b1 (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
end

/-! What `vcgen` has in the context, for the lemmas above. -/
theorem consts : 0 ≤ Int64.toInt 0 ∧ 0 ≤ Int64.toInt 1 ∧ 0 ≤ Int64.toInt 2 ∧ 0 ≤ Int64.toInt 3 ∧ 0 ≤ Int64.toInt 4 ∧ Int64.toInt 0 ≤ Int64.toInt 3 ∧ Int64.toInt 0 ≤ Int64.toInt 4 ∧ Int64.toInt 0 ≤ Int64.toInt 2048 := by decide
theorem lt_size {i n : Int64} {s : Nat} (h : i < n) (e : (s : Int) = n.toInt) : i.toInt < s := by rw [Int64.lt_iff_toInt_lt] at h; omega
theorem step_int {i n : Int64} {m : Nat} (h0 : 0 ≤ i.toInt) (h : i < n) (hm : (n.toInt - i.toInt).toNat = m) : 0 ≤ (i + 1).toInt ∧ (i + 1).toInt ≤ n.toInt ∧ (n.toInt - (i + 1).toInt).toNat < m := by
  rw [Int64.lt_iff_toInt_lt] at h
  have := n.toInt_lt
  have : (i + 1).toInt = i.toInt + 1 := by rw [Int64.toInt_add, show Int64.toInt 1 = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  omega
theorem lt_len {br : Slice bitReaderShifted} {i n : Int64} (e : (br.data.size : Int) = n.toInt) (h : i < n) : i < br.len := by
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq]; exact lt_size h e
theorem not_lt_len {br : Slice bitReaderShifted} {i n : Int64} (e : (br.data.size : Int) = n.toInt) (h : ¬ i < n) : ¬ i < br.len := by
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq]; rw [Int64.lt_iff_toInt_lt] at h; omega
theorem lt_four {s : Nat} {i : Int64} (e : (s : Int) = 4) (h : i < 4) : i.toInt < s := by rw [Int64.lt_iff_toInt_lt, show Int64.toInt 4 = 4 from rfl] at h; omega
theorem mask_int {d : Decoder} {x : UInt16} {y : Int64} (h : valid d) (hy : y.toInt = Int64.toInt 0 + (conv (x &&& 2047) : Int64).toInt) : 0 ≤ y.toInt ∧ y.toInt < d.dt.single.data.size := by
  have := mask_lt h (x := x); rw [hy, show Int64.toInt 0 = 0 from rfl]; omega
theorem mask_2048 {x : UInt16} : 0 ≤ (conv (x &&& 2047) : Int64).toInt ∧ (conv (x &&& 2047) : Int64).toInt < Int64.toInt 2048 - Int64.toInt 0 := by
  rw [mask, show Int64.toInt 2048 = 2048 from rfl, show Int64.toInt 0 = 0 from rfl]; omega
theorem table_size {d : Decoder} (h : valid d) : Int64.toInt 2048 ≤ d.dt.single.data.size := by have := h.2; rw [show Int64.toInt 2048 = 2048 from rfl]; omega
/-- Small blocks go to `decompress4X8bit`. -/
theorem not_small {d : Decoder} {dst : Slice UInt8} {P : Prop} (h : (decide (dst.len < 800) && decide (d.actualTableLog ≤ 8)) = true) (g : (800 : Int) ≤ dst.data.size ∨ (8 : Int) < d.actualTableLog.toNat) : P := by
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Int64.lt_iff_toInt_lt, len_int, show Int64.toInt 800 = 800 from rfl, UInt8.le_iff_toNat_le, show UInt8.toNat 8 = 8 from rfl] at h
  omega
/-- The assembly is only for four full windows. -/
theorem can_use {a : Slice bitReaderShifted} {x0 x1 x2 : Bool} {A B C : Prop} {P0 P1 P2 P3 : Sort _}
    (h0 : (A ∧ ∃ _ : P0, x0 = true ↔ (8 : Int) ≤ (a.data[(Int64.toInt 0).toNat]!).off.toNat) ∨ ¬ A ∧ x0 = false)
    (h1 : (x0 = true ∧ ∃ _ : P1, x1 = true ↔ (8 : Int) ≤ (a.data[(Int64.toInt 1).toNat]!).off.toNat) ∨ ¬ x0 = true ∧ x1 = false)
    (h2 : (x1 = true ∧ ∃ _ : P2, x2 = true ↔ (8 : Int) ≤ (a.data[(Int64.toInt 2).toNat]!).off.toNat) ∨ ¬ x1 = true ∧ x2 = false)
    (h3 : (x2 = true ∧ ∃ _ : P3, B ↔ (8 : Int) ≤ (a.data[(Int64.toInt 3).toNat]!).off.toNat) ∨ ¬ x2 = true ∧ C) (hB : B) (hC : ¬ C) :
    A ∧ ∀ j, j < 4 → 8 ≤ (a.data[j]!).off.toNat := by
  rcases h3 with ⟨a2, -, b3⟩ | ⟨-, q⟩
  · rcases h2 with ⟨a1, -, b2⟩ | ⟨-, q⟩
    · rcases h1 with ⟨a0, -, b1⟩ | ⟨-, q⟩
      · rcases h0 with ⟨A, -, b0⟩ | ⟨-, q⟩
        · have b0 := b0.1 a0; have b1 := b1.1 a1; have b2 := b2.1 a2; have b3 := b3.1 hB
          refine ⟨A, fun j hj => ?_⟩
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact Int.ofNat_le.1 b0
          · exact Int.ofNat_le.1 b1
          · exact Int.ofNat_le.1 b2
          · exact Int.ofNat_le.1 b3
        · rw [q] at a0; exact absurd a0 (by decide)
      · rw [q] at a1; exact absurd a1 (by decide)
    · rw [q] at a2; exact absurd a2 (by decide)
  · exact absurd q hC
theorem syms {A B : Prop} {x : Int64} (h : A ∧ x = 14 ∨ ¬ A ∧ (B ∧ x = 7 ∨ ¬ B ∧ x = 5)) : 2 ≤ x.toInt ∧ x.toInt ≤ 100 := by
  rcases h with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> decide
theorem syms_14 {A B : Prop} (h : A ∨ ¬ A ∧ (B ∧ (14 : Int64) = 7 ∨ ¬ B ∧ (14 : Int64) = 5)) : A := by
  rcases h with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
  · exact h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
theorem syms_7 {A B : Prop} (h : A ∧ (7 : Int64) = 14 ∨ ¬ A ∧ (B ∨ ¬ B ∧ (7 : Int64) = 5)) : B := by
  rcases h with ⟨-, h⟩ | ⟨-, h | ⟨-, h⟩⟩
  · exact absurd h (by decide)
  · exact h
  · exact absurd h (by decide)
/-- One of the three functions has run. -/
theorem looped_any {A B : Prop} {d : Decoder} {b c : Slice bitReaderShifted} {src dst dst' : Slice UInt8} {ev limit k : Int64}
    (h : (A ∧ ∃ k' c' x, looped4 d b c' dst x ev limit src k' ∧ dst' = x ∧ c = c' ∧ k = k') ∨ ¬ A ∧ ((B ∧ ∃ k' c' x, looped4 d b c' dst x ev limit src k' ∧ dst' = x ∧ c = c' ∧ k = k') ∨
      ¬ B ∧ ∃ k' c' x, looped4 d b c' dst x ev limit src k' ∧ dst' = x ∧ c = c' ∧ k = k')) : looped4 d b c dst dst' ev limit src k := by
  rcases h with ⟨-, _, _, _, l, rfl, rfl, rfl⟩ | ⟨-, ⟨-, _, _, _, l, rfl, rfl, rfl⟩ | ⟨-, _, _, _, l, rfl, rfl, rfl⟩⟩ <;> exact l
theorem and_l {A P X Y : Prop} (f : A ∧ P → X ∧ Y) (a : A) (p : P) : X := (f ⟨a, p⟩).1
theorem and_r {A P X Y : Prop} (f : A ∧ P → X ∧ Y) (a : A) (p : P) : Y := (f ⟨a, p⟩).2
theorem and_f {A P X : Prop} (f : A ∧ P → X) (a : A) (p : P) : X := f ⟨a, p⟩
theorem size_len {α} [Inhabited α] (s : Slice α) : (s.data.size : Int) = Int64.toInt s.len := (Slice.toInt_len s).symm
theorem len_pos {α} [Inhabited α] (s : Slice α) : Int64.toInt 0 ≤ Int64.toInt s.len := by rw [Slice.toInt_len, show Int64.toInt 0 = 0 from rfl]; exact Int.natCast_nonneg _
theorem size_trans {a b : Nat} {c : Int} (h : a = b) (e : (b : Int) = c) : (a : Int) = c := h ▸ e
theorem size_small {a b : Slice UInt8} {n : Int} (h : (a.data.size : Int) = Int64.toInt b.len) (e : (b.data.size : Int) < n) : (a.data.size : Int) < n := by rw [len_int] at h; omega
theorem same_size' {a b : Slice UInt8} (h : (a.data.size : Int) = Int64.toInt b.len) : (a.data.size : Int) = b.data.size := by rw [h, len_int]
section
variable {d : Decoder} {src dst dst1 a : Slice UInt8} {br br0 br1 br2 : Slice bitReaderShifted} {i start ev base remain offset : Int64} {left' : UInt64}
theorem four_lt (h : split4 src br i start) (hs : br1.data.size = br.data.size) : Int64.toInt 0 < br1.data.size ∧ Int64.toInt 1 < br1.data.size ∧ Int64.toInt 2 < br1.data.size ∧ Int64.toInt 3 < br1.data.size := by
  have := (split_len h).1
  rw [show Int64.toInt 0 = 0 from rfl, show Int64.toInt 1 = 1 from rfl, show Int64.toInt 2 = 2 from rfl, show Int64.toInt 3 = 3 from rfl]; omega
theorem last_slice (h : split4 src br i start) : 0 ≤ start.toInt ∧ start.toInt ≤ Int64.toInt src.len ∧ Int64.toInt src.len ≤ src.data.size ∧
    ((src.data.size : Int) < 281474976710656 → (a.data.size : Int) = Int64.toInt src.len - start.toInt → (a.data.size : Int) < 281474976710656) := by
  obtain ⟨-, b, c⟩ := split_len h; rw [len_int]; omega
theorem next_slice (h : split4 src br i start) (h3 : i < 3) (hl : (src.data.size : Int) < 281474976710656) (h10 : ¬ src.len < 10)
    (ho : ¬ src.len ≤ start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)) :
    start.toInt ≤ (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)).toInt ∧
    (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)).toInt ≤ src.data.size ∧
    ((a.data.size : Int) = (start + ((conv src.data[(i * 2).toInt.toNat]! : Int64) ||| (conv src.data[(i * 2 + 1).toInt.toNat]! : Int64) <<< 8)).toInt - start.toInt → (a.data.size : Int) < 281474976710656) := by
  have n := split_next h h3 hl h10
  obtain ⟨-, -, -, b, -⟩ := split_def h
  rw [Int64.le_iff_toInt_le, len_int] at ho
  have := from4_mono (src := nb src) (Nat.le_succ i.toInt.toNat)
  rw [Nat.succ_eq_add_one] at this
  omega
theorem inner_lt (h : inner4 d src br dst ev base i offset left') (hi : i < 4) (h1 : br1.data.size = br.data.size) (h2 : br2.data.size = br1.data.size) : i.toInt < br.data.size ∧ i.toInt < br1.data.size ∧ i.toInt < br2.data.size := by
  have := lt_four (inner_def h).1 hi; omega
theorem closed_none {P : Prop} {e : Option Go2Lean.Err} (h : inner4 d src br dst1 ev base i offset left') (hk : (dst.data.size : Int) < 281474976710656) (hz : (dst1.data.size : Int) = Int64.toInt dst.len) (h0 : ¬ 0 < left')
    (f : done' br.data[i.toInt.toNat]! → e = none) (he : ¬ e = none) : P := absurd (f (inner_closed h hk hz h0)) he
theorem outer_all {decoded : Int64} {P : Prop} (h : outer4 d src br dst1 ev base remain decoded i) (hi : ¬ i < 4) (hz : (dst1.data.size : Int) = Int64.toInt dst.len) (he : ¬ dst.len = decoded) : P := absurd (outer_whole h hi hz).2 he
end
end huffgo
