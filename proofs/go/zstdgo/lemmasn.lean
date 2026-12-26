import zstdgo.lemmas
/-! What `readNCount` reads is what the input says: the steps of `Bridge/InputFacts.lean`, for the values that Go has. -/
open Go2Lean
open Zstd Zstd.Input
set_option linter.unusedVariables false
namespace zstdgo
abbrev probs (s : fseDecoder) (n k : Nat) : List Int := (s.norm.data.toList.map (·.toInt)).take n ++ List.replicate k 0
/-- A reader that has only these numbers: fse's readNCount fills in the same ones. -/
@[reducible] def numbers (norm : Slice Int16) (n : UInt16) (log : UInt8) : fseDecoder := { norm := norm, symbolLen := n, actualTableLog := log }
theorem Valid_of {a : Slice Int16} {n : UInt16} {l : UInt8} (h : valid a n l) : Zstd.Fse.Valid l.toNat ((a.data.toList.map Int16.toInt).take n.toNat) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [← List.map_take]
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h5 q hq
  · rw [List.map_map]; exact h6
theorem and65535 (b : UInt32) : (b &&& 65535).toNat = b.toNat % 65536 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
theorem and15 (b : UInt32) : (b &&& 15).toNat = b.toNat % 16 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
theorem and31 (c : UInt64) : (c &&& 31).toNat = c.toNat % 32 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5

/-! ## The window -/
theorem same_refl {a : Slice UInt8} : same a a := Eq.refl a
theorem same_trans {a b c : Slice UInt8} (h1 : same a b) (h2 : same b c) : same a c := Eq.trans h1 h2
theorem use_trans {b c : Slice UInt8} (h2 : same b c) {a : Slice UInt8} {h1 : same a b} : same a c := Eq.trans h1 h2
theorem use_same {a b : Slice UInt8} (h : same a b) : (a.data.size : Int) = b.data.size := by cases h; rfl
variable {buf buf2 : Slice UInt8} {off off' off0 : Int64} {bc bc' : UInt64} {b w : UInt32}
/-- `window`, with the number of the bits that are used up. -/
def Win (buf : Slice UInt8) (off : Int64) (k : Nat) (b : UInt32) : Prop :=
  8 * off.toInt.toNat + k + 8 ≤ 8 * buf.data.size → b.toNat = Huff.stream (Bridge.nb buf) / 2 ^ (8 * off.toInt.toNat) % 2 ^ 32 / 2 ^ k
theorem win_of (h : window buf off bc b) : Win buf off bc.toNat b := h
theorem of_win {k : Nat} (h : Win buf off k b) (e : 8 * off.toInt.toNat + bc.toNat + 8 ≤ 8 * buf.data.size → k = bc.toNat) : window buf off bc b := fun hp => by
  have := e hp; subst this; exact h hp
theorem win_load (h : word buf off w) {k : Nat} (h4 : (buf.data.size : Int) - off.toInt ≤ 4 ∨ k ≤ 24) (h0 : 0 ≤ off.toInt) : Win buf off k (if k < 32 then w >>> UInt32.ofNat k else 0) := by
  intro hp
  have : k ≤ 24 := by omega
  rw [ite_eq_left (by omega), UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := k) (by omega), Nat.shiftRight_eq_div_pow, h]
theorem window_start (h : word buf off w) : window buf off 4 (w >>> 4) := by
  intro _
  rw [UInt32.toNat_shiftRight, h]; simp [Nat.shiftRight_eq_div_pow]
/-- `Uint32` reads the last 4 bytes. -/
theorem use_word {n : Int} (h : 4 ≤ n - (n - 4) → word buf off w) : word buf off w := h (by omega)
theorem win_shift {k : Nat} (h : Win buf off k b) (m : Nat) (hm : m < 32) : Win buf off (k + m) (b >>> UInt32.ofNat m) := by
  intro hp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (a := m) (by omega), Nat.shiftRight_eq_div_pow, h (by omega), Nat.div_div_eq_div_mul, Nat.pow_add]
theorem win_shift2 {k : Nat} (h : Win buf off k b) : Win buf off (k + 2) (b >>> 2) := win_shift h 2 (by omega)
theorem win_shift16 {k : Nat} (h : Win buf off k b) : Win buf off (k + 16) (b >>> 16) := win_shift h 16 (by omega)
/-- The bits of the window are those of the input, as far as they are sure. -/
theorem win_bits {k : Nat} (h : Win buf off k b) (h0 : 0 ≤ off.toInt) (m : Nat) (hm : k + m ≤ 32 ∨ (buf.data.size : Int) - off.toInt ≤ 5)
    (hp : 8 * off.toInt.toNat + k + m ≤ 8 * buf.data.size - 8) : b.toNat % 2 ^ m = Huff.stream (Bridge.nb buf) / 2 ^ (8 * off.toInt.toNat + k) % 2 ^ m := by
  by_cases h8 : 8 ≤ buf.data.size
  · rw [h (by omega), Nat.pow_add 2 (8 * _), ← Nat.div_div_eq_div_mul]
    generalize Huff.stream _ / 2 ^ (8 * off.toInt.toNat) = X
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < m
    · simp [hi, show i + k < 32 by omega]
    · simp [hi]
  · by_cases h1 : 1 ≤ buf.data.size
    · rw [h (by omega), Nat.pow_add 2 (8 * _), ← Nat.div_div_eq_div_mul]
      generalize Huff.stream _ / 2 ^ (8 * off.toInt.toNat) = X
      refine Nat.eq_of_testBit_eq fun i => ?_
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i < m
      · simp [hi, show i + k < 32 by omega]
      · simp [hi]
    · obtain rfl : m = 0 := by omega
      simp [Nat.mod_one]

/-! ## The steps -/
variable {s s' : fseDecoder} {n n0 n' : UInt16} {tot tot' r r' : Int32} {prev prev0 : Bool} {off1 : Int64}
theorem follows_start (h : word buf off0 w) (hl : s.actualTableLog.toNat = (w &&& 15).toNat + 5) (h0 : 0 ≤ off0.toInt) (hr : r.toInt = 2 ^ s.actualTableLog.toNat + 1) :
    follows buf off0 s 0 0 0 r false off0 4 := by
  rw [and15] at hl
  have e : r.toInt.toNat = 2 ^ s.actualTableLog.toNat + 1 := by rw [hr]; exact Int.toNat_natCast (2 ^ s.actualTableLog.toNat + 1)
  refine ⟨?_, ?_, ?_, by simp, by simp⟩
  · simpa [e] using Follows.start
  · rw [h] at hl; omega
  · simp [hr]
theorem use_log {n : UInt64} (h : n = conv ((w &&& 15) + 5)) (h9 : n.toNat ≤ 9) : (conv n : UInt8).toNat = (w &&& 15).toNat + 5 ∧ 5 ≤ n.toNat ∧ n.toNat = (w &&& 15).toNat + 5 := by
  have e : n.toNat = (w &&& 15).toNat + 5 := by
    have h5 : (w &&& 15).toNat < 16 := by rw [and15]; omega
    rw [h, conv_uint32_uint64, UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
  exact ⟨by rw [(width_start (n := n) (by omega) h9).2.2.1, e], by omega, e⟩
theorem follows_start' {s : fseDecoder} (h : word buf off0 w) (h9 : (conv ((w &&& 15) + 5) : UInt64).toNat ≤ 9) (h0 : 0 ≤ off0.toInt) (hl : s.actualTableLog = conv (conv ((w &&& 15) + 5) : UInt64)) :
    follows buf off0 s 0 0 0 ((if (conv ((w &&& 15) + 5) : UInt64).toNat < 32 then (1 : Int32) <<< Int32.ofNat (conv ((w &&& 15) + 5) : UInt64).toNat else 0) + 1) false off0 4 := by
  obtain ⟨a, a', a''⟩ := use_log rfl h9
  refine follows_start h (by rw [hl]; exact a) h0 ?_
  rw [hl, a]
  generalize (conv ((w &&& 15) + 5) : UInt64) = n at *
  have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    have : n.toNat = 5 ∨ n.toNat = 6 ∨ n.toNat = 7 ∨ n.toNat = 8 ∨ n.toNat = 9 := by omega
    simpa [← UInt64.toNat_inj] using this
  rw [← a'']
  rcases this with h | h | h | h | h <;> subst h <;> decide
theorem follows_ones (h : follows buf off0 s n n0 tot r prev off bc) (hw : window buf2 off bc b) (hs : same buf buf2) (hb : b &&& 65535 = 65535) (hprev : prev = true) (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt)
    (hm : bc.toNat ≤ 7 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hn : n.toNat ≤ n0.toNat) (hn3 : n0.toNat ≤ 10000)
    (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + bc.toNat + 16) : follows buf off0 s n (n0 + 24) tot r prev off' bc' := by
  subst hprev; cases hs
  have hn' : (n0 + 24).toNat = n0.toNat + 24 := by rw [UInt16.toNat_add]; simp; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hb' : b.toNat % 65536 = 65535 := by rw [← and65535, hb]; rfl
  have := h1.ones 8 (w := b.toNat) (fun m hm' hp' => win_bits (win_of hw) h0 m (by omega) hp') hb'
  refine ⟨?_, h2, h3, h4, by omega⟩
  rw [List.append_assoc, List.replicate_append_replicate] at this
  rwa [show (n0 + 24).toNat - n.toNat = n0.toNat - n.toNat + 3 * 8 by omega, show 8 * off'.toInt.toNat + bc'.toNat = 8 * off.toInt.toNat + bc.toNat + 2 * 8 by omega]
theorem follows_three (h : follows buf off0 s n n0 tot r prev off bc) (hw : window buf2 off bc b) (hs : same buf buf2) (hb : b &&& 3 = 3) (hprev : prev = true) (h0 : 0 ≤ off.toInt)
    (hm : bc.toNat ≤ 21 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hn : n.toNat ≤ n0.toNat) (hn' : n0.toNat ≤ 10000) (hb' : bc.toNat ≤ 1000000) : follows buf off0 s n (n0 + 3) tot r prev off (bc + 2) := by
  subst hprev; cases hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 : (n0 + 3).toNat = n0.toNat + 3 := by rw [UInt16.toNat_add]; simp; omega
  have e2 : (bc + 2).toNat = bc.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  have hb' : b.toNat % 4 = 3 := by rw [← and3, hb]; rfl
  have := h1.three (w := b.toNat) (fun hp' => win_bits (win_of hw) h0 2 (by omega) hp') hb'
  refine ⟨?_, h2, h3, h4, by omega⟩
  rw [List.append_assoc, List.replicate_append_replicate] at this
  rwa [show (n0 + 3).toNat - n.toNat = n0.toNat - n.toNat + 3 by omega, e2]
theorem follows_last (h : follows buf off0 s n n0 tot r prev off bc) (hw : window buf2 off bc b) (hs : same buf buf2) (hb : ¬ b &&& 3 = 3) (hprev : prev = true) (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt)
    (hm : bc.toNat ≤ 21 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hn : n.toNat ≤ n0.toNat) (hn3 : n0.toNat ≤ 10000)
    (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + bc.toNat + 2) : follows buf off0 s n (n0 + conv (b &&& 3)) tot r false off' bc' := by
  subst hprev; cases hs
  have hn' : (n0 + conv (b &&& 3)).toNat = n0.toNat + b.toNat % 4 := by rw [UInt16.toNat_add, conv_uint32_uint16, and3]; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hb' : b.toNat % 4 ≠ 3 := fun q => hb (by rw [← UInt32.toNat_inj, and3, q]; rfl)
  have := h1.last (w := b.toNat) (fun hp' => win_bits (win_of hw) h0 2 (by omega) hp') hb'
  refine ⟨?_, h2, h3, by simp, by omega⟩
  rw [List.append_assoc, List.replicate_append_replicate] at this
  rwa [show (n0 + conv (b &&& 3)).toNat - n.toNat = n0.toNat - n.toNat + b.toNat % 4 by omega, show 8 * off'.toInt.toNat + bc'.toNat = 8 * off.toInt.toNat + bc.toNat + 2 by omega]
theorem follows_moved (h : follows buf off0 s n n0 tot r prev off bc) (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt) (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + bc.toNat) :
    follows buf off0 s n n0 tot r prev off' bc' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, h2, h3, h4, by omega⟩
  rwa [show 8 * off'.toInt.toNat + bc'.toNat = 8 * off.toInt.toNat + bc.toNat by omega]
theorem ints_take {a b : Slice Int16} {m : Nat} {v : Int16} (hs : b.data.size = a.data.size) (hm : m < a.data.size) (h : ∀ k : Nat, b.data[k]! = if k = m then v else a.data[k]!) :
    (b.data.toList.map (·.toInt)).take (m + 1) = (a.data.toList.map (·.toInt)).take m ++ [v.toInt] := by
  rw [← List.map_take, take_succ_of_update hs hm h, List.map_append, List.map_take]; rfl
/-- A zero that Go writes was known before. -/
theorem follows_zero (h : follows buf off0 s n n0 tot r prev off bc) {i : Nat} (hi : i = n.toNat) (hu : ∀ k : Nat, s'.norm.data[k]! = if k = i then 0 else s.norm.data[k]!)
    (hs : s'.norm.data.size = s.norm.data.size) (hl : s'.actualTableLog = s.actualTableLog) (hn : n.toNat < n0.toNat) (hz : n.toNat < s.norm.data.size) : follows buf off0 s' (n + 1) n0 tot r prev off bc := by
  subst hi
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 : (n + 1).toNat = n.toNat + 1 := by have := n0.toNat_lt; rw [UInt16.toNat_add]; simp; omega
  refine ⟨?_, by rw [hl]; exact h2, by rw [hl]; exact h3, h4, h5⟩
  rw [hl, e1, ints_take hs hz hu, List.append_assoc]
  have : n0.toNat - n.toNat = (n0.toNat - (n.toNat + 1)) + 1 := by omega
  rw [this, List.replicate_succ] at h1
  exact h1

/-- Go has read the number `c`, in `m` bits. -/
def Got (b : UInt32) (r c : Int32) (m : UInt64) : Prop :=
  val r.toInt.toNat (b.toNat % 2 ^ Input.width r.toInt.toNat) = c.toInt.toNat ∧ size r.toInt.toNat (b.toNat % 2 ^ Input.width r.toInt.toNat) = m.toNat ∧ 0 ≤ c.toInt ∧ Input.width r.toInt.toNat ≤ 10
theorem width_nb {t : Int32} {nb : UInt64} (hw : width t nb) (h2 : t.toInt ≤ r.toInt) (h3 : r.toInt < 2 * t.toInt) :
    Input.width r.toInt.toNat = nb.toNat ∧ (2 : Nat) ^ (nb.toNat - 1) = t.toInt.toNat ∧ short r.toInt.toNat = (2 * t.toInt - 1 - r.toInt).toNat := by
  have hf := width_facts hw
  have hp : (2 : Nat) ^ (nb.toNat - 1) = t.toInt.toNat := by rw [hw.2.2]; exact (Int.toNat_natCast (2 ^ (nb.toNat - 1))).symm
  have e := width_eq (most := r.toInt.toNat) (k := nb.toNat) (by omega) (by omega) (by omega)
  have := (width_of (most := r.toInt.toNat) (by omega)).2.2
  refine ⟨e, hp, ?_⟩
  unfold short; rw [this, e, hp]; omega
theorem got {t : Int32} {nb : UInt64} {x : Int32} (hx : x.toBitVec.toNat = b.toNat) (hw : width t nb) (h2 : t.toInt ≤ r.toInt) (h3 : r.toInt < 2 * t.toInt) :
    ((x &&& (t - 1)).toInt < (2 * t - 1 - r).toInt → Got b r (x &&& (t - 1)) (nb - 1)) ∧
    ((2 * t - 1 - r).toInt ≤ (x &&& (t - 1)).toInt → (x &&& (2 * t - 1)).toInt < t.toInt → Got b r (x &&& (2 * t - 1)) nb) ∧
    ((2 * t - 1 - r).toInt ≤ (x &&& (t - 1)).toInt → t.toInt ≤ (x &&& (2 * t - 1)).toInt → Got b r ((x &&& (2 * t - 1)) - (2 * t - 1 - r)) nb) := by
  have hf := width_facts hw
  obtain ⟨e1, e2, e3⟩ := width_nb hw h2 h3
  have hm : (t - 1).toInt = 2 ^ (nb.toNat - 1) - 1 := by
    rw [Int32.toInt_sub, show (1 : Int32).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega), hw.2.2]
  have a := and_mask x (t - 1) _ (by omega) hm
  have hm2 := mask2 hw
  have c := and_mask x (2 * t - 1) _ (by omega) hm2.1
  have d := max_int hf.2.2.1 hf.2.2.2.1 h2 h3
  have e4 : (2 : Nat) ^ nb.toNat = 2 * 2 ^ (nb.toNat - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hn : (nb - 1).toNat = nb.toNat - 1 := by rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le]; omega
  have q : b.toNat % 2 ^ nb.toNat % 2 ^ (nb.toNat - 1) = b.toNat % 2 ^ (nb.toNat - 1) := by rw [e4, Nat.mod_mul_left_mod]
  rw [hx] at a c
  unfold Got val size
  rw [e1, e3, q, hn]
  have q10 := hf.2.1
  refine ⟨fun k => ?_, fun k k' => ?_, fun k k' => ?_⟩
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact ⟨by omega, rfl, by omega, q10⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; exact ⟨by omega, rfl, by omega, q10⟩
  · have := (count_high x hw h2 h3 (Int32.le_iff_toInt_le.2 k')).1
    have k2 : ((x &&& (2 * t - 1)) - (2 * t - 1 - r)).toInt = (x &&& (2 * t - 1)).toInt - (2 * t.toInt - 1 - r.toInt) := by
      rw [Int32.toInt_sub, d, Int.bmod_eq_of_le] <;> omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨by omega, rfl, this.1, q10⟩

theorem use_got1 {t : Int32} {x : Int32} (h : (x &&& (t - 1)).toInt < (2 * t - 1 - r).toInt) {nb : UInt64} (hx : x.toBitVec.toNat = b.toNat) (h3 : r.toInt < 2 * t.toInt) (h2 : t.toInt ≤ r.toInt)
    (hw : width t nb) : Got b r (x &&& (t - 1)) (nb - 1) := (got hx hw h2 h3).1 h
theorem use_got2 {t : Int32} {x : Int32} (h : (2 * t - 1 - r).toInt ≤ (x &&& (t - 1)).toInt) {nb : UInt64} (hx : x.toBitVec.toNat = b.toNat) (h3 : r.toInt < 2 * t.toInt) (h2 : t.toInt ≤ r.toInt)
    (hw : width t nb) (h' : (x &&& (2 * t - 1)).toInt < t.toInt) : Got b r (x &&& (2 * t - 1)) nb := (got hx hw h2 h3).2.1 h h'
theorem use_got3 {t : Int32} {x : Int32} (h : (2 * t - 1 - r).toInt ≤ (x &&& (t - 1)).toInt) {nb : UInt64} (hx : x.toBitVec.toNat = b.toNat) (h3 : r.toInt < 2 * t.toInt) (h2 : t.toInt ≤ r.toInt)
    (hw : width t nb) (h' : t.toInt ≤ (x &&& (2 * t - 1)).toInt) : Got b r ((x &&& (2 * t - 1)) - (2 * t - 1 - r)) nb := (got hx hw h2 h3).2.2 h h'

/-- One more probability. -/
theorem follows_number (h : follows buf off0 s n n0 tot r prev0 off1 bc) (hprev0 : prev0 = false) (hn0 : n.toNat = n0.toNat) {k : Nat} (hw : Win buf2 off k b) (hb : same buf buf2) (hp0 : 8 * off.toInt + k = 8 * off1.toInt + bc.toNat) (h0 : 0 ≤ off1.toInt) {c : Int32} {m : UInt64} (hg : Got b r c m) (h1 : 1 < r.toInt) (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt)
    {i : Nat} (hi : i = n.toNat) {v : Int16} (hu : ∀ k : Nat, s'.norm.data[k]! = if k = i then v else s.norm.data[k]!) (hv : v.toInt = c.toInt - 1)
    (hs : s'.norm.data.size = s.norm.data.size) (hl : s'.actualTableLog = s.actualTableLog) (hz : n.toNat < s.norm.data.size) (hs' : s.norm.data.size = 256)
    (hr : r'.toInt = r.toInt - if c.toInt = 0 then 1 else c.toInt - 1) (ht' : tot'.toInt = tot.toInt + if c.toInt = 0 then 1 else c.toInt - 1) (hr' : 0 ≤ r'.toInt)
    (hm : k ≤ 22 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + k + m.toNat)
    (hprev : prev = decide (c - 1 = 0)) (hc1 : (c - 1).toInt = c.toInt - 1) : follows buf off0 s' (n + 1) (n + 1) tot' r' prev off' bc' := by
  have hd : decide (c - 1 = 0) = decide (c.toInt = 1) := decide_eq_decide.2 ⟨fun q => by rw [q] at hc1; have : (0 : Int32).toInt = 0 := rfl; omega, fun q => Int32.toInt_inj.1 (by rw [hc1, q]; rfl)⟩
  rw [hd] at hprev
  subst hi hprev hprev0; cases hb
  obtain rfl : n = n0 := UInt16.toNat_inj.1 hn0
  replace hw : ∀ m, k + m ≤ 32 ∨ (buf.data.size : Int) - off.toInt ≤ 5 → 8 * off.toInt.toNat + k + m ≤ 8 * buf.data.size - 8 → _ := fun m hm hp => win_bits hw h0 m hm hp
  obtain ⟨p1, p2, p3, p4, p5⟩ := h
  obtain ⟨g1, g2, g3, w⟩ := hg
  have e1 : (n + 1).toNat = n.toNat + 1 := by rw [UInt16.toNat_add]; simp; omega
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at p1
  have := p1.number (w := b.toNat) (by omega) (fun m' hm' hp' => by rw [hw m' (by omega) (by omega), show 8 * off.toInt.toNat + k = 8 * off1.toInt.toNat + bc.toNat by omega]) g1
  rw [g2] at this
  refine ⟨?_, by rw [hl]; exact p2, by rw [hl]; omega, ?_, by omega⟩
  · rw [hl, e1, ints_take hs hz hu, hv]
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    have a1 : ((c.toInt.toNat : Nat) : Int) - 1 = c.toInt - 1 := by omega
    have a2 : r.toInt.toNat - Fse.cells (c.toInt - 1) = r'.toInt.toNat := by
      unfold Fse.cells
      split at hr <;> split <;> omega
    rw [a1, a2] at this
    rw [show 8 * off'.toInt.toNat + bc'.toNat = 8 * off1.toInt.toNat + bc.toNat + m.toNat by omega,
      show (decide (c.toInt = 1)) = decide (c.toInt.toNat = 1) from decide_eq_decide.2 (by omega)]
    exact this
  · intro q; have := of_decide_eq_true q; rw [ite_eq_right (by omega)] at hr; omega

/-! ## The end -/
variable {t : UInt8}
theorem log_of {s : fseDecoder} (h5 : 5 ≤ s.actualTableLog.toNat) (h9 : s.actualTableLog.toNat ≤ 9) : (5 ≤ s.actualTableLog.toNat ∧ s.actualTableLog.toNat ≤ 9) := ⟨h5, h9⟩
theorem read_of (h : follows buf off0 s n n tot r prev off bc) (hr : r.toInt = 1) (h5 : 5 ≤ s.actualTableLog.toNat) (h9 : s.actualTableLog.toNat ≤ 9) (h0 : 0 ≤ off0.toInt) (h0' : 0 ≤ off.toInt)
    (hk : off0.toInt ≤ buf.data.size) (hn : s'.symbolLen = n) (hl : s'.actualTableLog = s.actualTableLog) (hs : s'.norm = s.norm) (hp : off'.toInt = off.toInt + (bc.toNat + 7) / 8) : read buf off0 s' off' := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := h
  have : prev = false := by cases prev with | false => rfl | true => have := p4 rfl; omega
  subst this
  unfold read
  rw [hn, hl, hs]
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil, hr] at p1
  exact Follows.read (l := Bridge.nb buf) Bridge.nb_lt (by rw [Bridge.nb_len]; omega) (by rw [Bridge.nb_len]; exact p1) ⟨h5, h9⟩ p2 p5 (by omega)
theorem codes_t (ht : (t.toNat : Int) ≤ 2) : Zstd.Dec.codes (Zstd.Dec.part t.toNat) = (conv maxTableSymbol.data[(t.toNat : Int).toNat]! : UInt16).toNat + 1 ∧ Zstd.Dec.codes (Zstd.Dec.part t.toNat) ≤ 53 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 := by
    have : t.toNat = 0 ∨ t.toNat = 1 ∨ t.toNat = 2 := by omega
    simpa [← UInt8.toNat_inj] using this
  rcases this with h | h | h <;> subst h <;> decide
theorem refused_of (h : follows buf off0 s n n0 tot r prev off bc) (hb : same buf buf2) (h5 : 5 ≤ s.actualTableLog.toNat) (h0 : 0 ≤ off0.toInt) (hk : off0.toInt ≤ buf.data.size) (hn : n.toNat ≤ n0.toNat)
    (hs : s.norm.data.size = 256) (hn' : n.toNat ≤ 256) (ht : (t.toNat : Int) ≤ 2) (h0' : 0 ≤ off.toInt)
    (bad : 53 < n0.toNat ∨ (conv maxTableSymbol.data[(t.toNat : Int).toNat]! : UInt16).toNat + 1 < n0.toNat ∨ ((conv maxTableSymbol.data[(t.toNat : Int).toNat]! : UInt16).toNat + 1 ≤ n0.toNat ∧ 1 < r.toInt) ∨
      (r.toInt = 1 ∧ (buf2.data.size : Int) - off.toInt ≤ 4 ∧ 24 < bc.toNat)) : refused t buf off0 := by
  cases hb
  obtain ⟨p1, p2, p3, p4, p5⟩ := h
  have c := codes_t ht
  have len : ((s.norm.data.toList.map fun x : Int16 => x.toInt).take n.toNat ++ List.replicate (n0.toNat - n.toNat) 0).length = n0.toNat := by simp; omega
  refine Follows.no (l := Bridge.nb buf) Bridge.nb_lt (by rw [Bridge.nb_len]; omega) (by rw [Bridge.nb_len]; exact p1) h5 p2 ?_
  rw [len, c.1]
  rcases bad with b | b | b | b
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · refine .inr (.inr ⟨by omega, ?_, by rw [Bridge.nb_len]; omega⟩)
    cases prev with | false => rfl | true => have := p4 rfl; omega
theorem refused_log (h : word buf off0 w) (h0 : 0 ≤ off0.toInt) (hk : off0.toInt ≤ buf.data.size) (bad : 9 < (w &&& 15).toNat + 5 ∨ (t = 1 ∧ 8 < (w &&& 15).toNat + 5)) : refused t buf off0 := by
  have h' : w.toNat = Huff.stream (Bridge.nb buf) / 2 ^ (8 * off0.toInt.toNat) % 2 ^ 32 := h
  rw [and15, h'] at bad
  refine no_log (l := Bridge.nb buf) Bridge.nb_lt (by rw [Bridge.nb_len]; omega) ?_
  have : Huff.stream (Bridge.nb buf) / 2 ^ (8 * off0.toInt.toNat) % 2 ^ 32 % 16 = Huff.stream (Bridge.nb buf) / 2 ^ (8 * off0.toInt.toNat) % 16 := by omega
  rw [← this]
  rcases bad with b | ⟨rfl, b⟩
  · split <;> omega
  · exact b
/-- The numbers don't add up yet, and there are no more codes. -/
theorem refused_more (h : follows buf off0 s n n0 tot r prev off bc) (hb : same buf buf2) (hr : ¬ r = 1) (h1 : 1 ≤ r.toInt) (h5 : 5 ≤ s.actualTableLog.toNat) (h0 : 0 ≤ off0.toInt) (hk : off0.toInt ≤ buf.data.size)
    (hn : n.toNat ≤ n0.toNat) (hs : s.norm.data.size = 256) (hn' : n.toNat ≤ 256) (ht : (t.toNat : Int) ≤ 2) (h0' : 0 ≤ off.toInt)
    (bad : ¬ (1 < r.toInt ∧ n0.toNat ≤ (conv maxTableSymbol.data[(t.toNat : Int).toNat]! : UInt16).toNat)) : refused t buf off0 := by
  have : r.toInt ≠ 1 := fun q => hr (Int32.toInt_inj.1 q)
  exact refused_of h hb h5 h0 hk hn hs hn' ht h0' (.inr (.inr (.inl (by omega))))
/-- When all numbers are read, they add up. -/
theorem total_eq (h : follows buf off0 s n n0 tot 1 prev off bc) (h9 : (s.actualTableLog.toNat : Int) ≤ 9) :
    tot = if s.actualTableLog.toNat < 32 then (1 : Int32) <<< Int32.ofNat s.actualTableLog.toNat else 0 := by
  obtain ⟨-, -, p3, -, -⟩ := h
  have e : tot.toInt = 2 ^ s.actualTableLog.toNat := by simpa using p3
  rw [← Int32.toInt_inj, e]
  generalize s.actualTableLog.toNat = m at *
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
theorem refused_imp {α : Type _} {e : Option α} (h : ¬ e = none → refused t buf off0) (h' : ¬ e = none) : refused t buf off0 := h h'
theorem refused_log' (h : word buf off0 w) (h0 : 0 ≤ off0.toInt) (hk : off0.toInt ≤ buf.data.size)
    (bad : 9 < (conv ((w &&& 15) + 5) : UInt64).toNat ∨ t = 1 ∧ 8 < (conv ((w &&& 15) + 5) : UInt64).toNat) : refused t buf off0 := by
  have e : (conv ((w &&& 15) + 5) : UInt64).toNat = (w &&& 15).toNat + 5 := by
    have h5 : (w &&& 15).toNat < 16 := by rw [and15]; omega
    rw [conv_uint32_uint64, UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
  rw [e] at bad
  exact refused_log h h0 hk bad

/-! ## Less than 4 bytes: `readNCount` reads a copy with zeros behind it -/
theorem copy_is {p a c d e : Slice UInt8} {pf}
    (h2 : ∀ k : Nat, a.data[k]! = if Int.toNat 0 ≤ k ∧ k < ((Slice.ofList (List.replicate 4 (0 : UInt8)) pf).data.size : Int).toNat then c.data[k - Int.toNat 0]! else (Slice.ofList (List.replicate 4 (0 : UInt8)) pf).data[k]!)
    (h3 : ∀ k : Nat, k < d.data.size → c.data[k]! = if k < e.data.size then e.data[k]! else d.data[k]!)
    (h5 : ∀ k : Nat, k < e.data.size → e.data[k]! = buf.data[off.toInt.toNat + k]!)
    (h4 : ∀ k : Nat, k < d.data.size → d.data[k]! = (Slice.ofList (List.replicate 4 (0 : UInt8)) pf).data[Int.toNat 0 + k]!)
    (h1 : ∀ k : Nat, k < p.data.size → p.data[k]! = a.data[Int.toNat 0 + k]!)
    (s1 : (p.data.size : Int) = a.data.size - 0) (s2 : a.data.size = (Slice.ofList (List.replicate 4 (0 : UInt8)) pf).data.size)
    (s3 : (d.data.size : Int) = (Slice.ofList (List.replicate 4 (0 : UInt8)) pf).data.size - 0) (s4 : (e.data.size : Int) = buf.data.size - off.toInt)
    (h0 : 0 ≤ off.toInt) (hk : off.toInt ≤ buf.data.size) :
    (Bridge.nb p).drop (0 : Int64).toInt.toNat = (Bridge.nb buf).drop off.toInt.toNat ++ List.replicate (4 - (buf.data.size - off.toInt.toNat)) 0 ∨ 4 < buf.data.size - off.toInt := by
  by_cases h4' : 4 < (buf.data.size : Int) - off.toInt
  · exact .inr h4'
  left
  rw [zeros_size] at s2 s3
  simp only [zeros_size] at h2
  have z (k : Nat) (hk : k < 4) : (Slice.ofList (List.replicate 4 (0 : UInt8)) pf).data[k]! = 0 := by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals simp [Slice.ofList]
  have e0 : (0 : Int64).toInt.toNat = 0 := rfl
  rw [e0, List.drop_zero]
  have ps : p.data.size = 4 := by omega
  refine List.ext_getElem (by rw [Bridge.nb_len, List.length_append, List.length_drop, Bridge.nb_len, List.length_replicate]; omega) fun i hi hj => ?_
  rw [Bridge.nb_len] at hi
  have hp : p.data[i]! = if i < e.data.size then buf.data[off.toInt.toNat + i]! else 0 := by
    rw [h1 i hi, h2, ite_eq_left (by simp; omega)]
    have q : Int.toNat 0 + i - Int.toNat 0 = i := by simp
    rw [q, h3 i (by omega)]
    split
    · exact h5 i (by assumption)
    · rw [h4 i (by omega)]; exact z _ (by simp; omega)
  have g : (Bridge.nb p)[i]'(by rw [Bridge.nb_len]; exact hi) = (p.data[i]!).toNat := by
    rw [← Bridge.nb_get hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Bridge.nb_len]; exact hi)]; rfl
  rw [g, hp, List.getElem_append]
  by_cases h : i < buf.data.size - off.toInt.toNat
  · rw [dite_cond_eq_true (eq_true (by rw [List.length_drop, Bridge.nb_len]; exact h)), ite_eq_left (by omega), List.getElem_drop, ← Bridge.nb_get (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Bridge.nb_len]; omega)]; rfl
  · rw [dite_cond_eq_false (eq_false (by rw [List.length_drop, Bridge.nb_len]; exact h)), ite_eq_right (by omega), List.getElem_replicate]; rfl
theorem refused_short {p : Slice UInt8} (hc : (Bridge.nb p).drop (0 : Int64).toInt.toNat = (Bridge.nb buf).drop off.toInt.toNat ++ List.replicate (4 - (buf.data.size - off.toInt.toNat)) 0 ∨ 4 < (buf.data.size : Int) - off.toInt)
    (h : refused t p 0) (h4 : (buf.data.size : Int) - off.toInt < 4) : refused t buf off := by
  replace hc := hc.resolve_right (by omega)
  unfold refused at h ⊢
  rw [hc] at h; exact h.less
theorem read_short {p : Slice UInt8} (hc : (Bridge.nb p).drop (0 : Int64).toInt.toNat = (Bridge.nb buf).drop off.toInt.toNat ++ List.replicate (4 - (buf.data.size - off.toInt.toNat)) 0 ∨ 4 < (buf.data.size : Int) - off.toInt)
    (h : read p 0 s off') (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt) (h4 : (buf.data.size : Int) - off.toInt < 4) (hu : off'.toInt ≤ buf.data.size - off.toInt) (e : off1.toInt = off.toInt + off'.toInt) : read buf off s off1 := by
  replace hc := hc.resolve_right (by omega)
  unfold read at h ⊢
  rw [hc, show off'.toInt.toNat - (0 : Int64).toInt.toNat = off1.toInt.toNat - off.toInt.toNat by have : (0 : Int64).toInt.toNat = 0 := rfl; omega] at h
  exact h.less (by rw [List.length_drop, Bridge.nb_len]; omega)
theorem refused_past {p : Slice UInt8} (hc : (Bridge.nb p).drop (0 : Int64).toInt.toNat = (Bridge.nb buf).drop off.toInt.toNat ++ List.replicate (4 - (buf.data.size - off.toInt.toNat)) 0 ∨ 4 < (buf.data.size : Int) - off.toInt)
    (h : read p 0 s off') (h4 : (buf.data.size : Int) - off.toInt < 4) (h0 : 0 ≤ off.toInt) (hk : off.toInt ≤ buf.data.size) (hu : (buf.data.size : Int) - off.toInt < off'.toInt) : refused t buf off := by
  replace hc := hc.resolve_right (by omega)
  unfold read at h; unfold refused
  rw [hc] at h
  exact h.past (by rw [List.length_drop, Bridge.nb_len]; have : (0 : Int64).toInt.toNat = 0 := rfl; omega)
end zstdgo
