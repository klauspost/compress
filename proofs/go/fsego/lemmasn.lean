import fsego.lemmas
import zstdgo.count
/-! `readNCount` reads what the input says: the steps are those of zstd's reader, in `zstdgo/lemmasn.lean`. This one goes on when there are more
than 256 codes, and refuses them at the end. From then on `held` says only that. -/
open Go2Lean Bridge
open Zstd Zstd.Input
set_option linter.unusedVariables false
namespace fsego
abbrev nu (s : Scratch) : zstdgo.fseDecoder := zstdgo.numbers s.norm s.symbolLen s.actualTableLog
theorem eq_same {a b : Slice UInt8} : fsego.eq a b = zstdgo.same a b := rfl
theorem moved_is {a b : Int64} {n : UInt64} : moved a b n = zstdgo.moved a b n := rfl
theorem width_is {t : Int32} {nb : UInt64} : width t nb = zstdgo.width t nb := rfl
theorem word_is {b : Slice UInt8} {o : Int64} {x : UInt32} : word b o x = zstdgo.word b o x := rfl
theorem window_is {b : Slice UInt8} {o : Int64} {c : UInt64} {x : UInt32} : window b o c x = zstdgo.window b o c x := rfl
theorem run_is {c n : UInt16} {bc : UInt64} {b : UInt32} {buf : Slice UInt8} {off : Int64} : run c n bc b buf off = zstdgo.run c n bc b buf off := rfl
variable {buf buf2 : Slice UInt8} {off off' off0 off1 : Int64} {bc bc' : UInt64} {b w : UInt32} {s s' : Scratch} {n n0 n0' : UInt16} {tot tot' r r' : Int32} {prev prev' prev0 : Bool}

/-! ## The steps -/
theorem held.map (h : held buf off0 s n n0 tot r prev off bc) (f : zstdgo.follows buf off0 (nu s) n n0 tot r prev off bc → zstdgo.follows buf off0 (nu s) n n0' tot r prev' off' bc') :
    held buf off0 s n n0' tot r prev' off' bc' := ⟨fun q => ⟨(h.1 q).1, f (h.1 q).2⟩, h.2⟩
theorem held_start (h : zstdgo.word buf off0 w) (h9 : (conv ((w &&& 15) + 5) : UInt64).toNat ≤ 9) (h0 : 0 ≤ off0.toInt) (hl : s.actualTableLog = conv (conv ((w &&& 15) + 5) : UInt64)) (hs : s.norm.data.size = 256) :
    held buf off0 s 0 0 0 ((if (conv ((w &&& 15) + 5) : UInt64).toNat < 32 then (1 : Int32) <<< Int32.ofNat (conv ((w &&& 15) + 5) : UInt64).toNat else 0) + 1) false off0 4 :=
  ⟨fun _ => ⟨zstdgo.filled_zero hs, zstdgo.follows_start' (s := nu s) h h9 h0 hl⟩, fun q => absurd q (by decide)⟩
theorem held_ones (h : held buf off0 s n n0 tot r prev off bc) (hw : zstdgo.window buf2 off bc b) (hs : zstdgo.same buf buf2) (hb : b &&& 65535 = 65535) (hprev : prev = true) (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt)
    (hm : bc.toNat ≤ 7 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hn : n.toNat ≤ n0.toNat) (hn3 : n0.toNat ≤ 10000) (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + bc.toNat + 16) :
    held buf off0 s n (n0 + 24) tot r prev off' bc' := h.map fun q => zstdgo.follows_ones q hw hs hb hprev h0 h0' hm hn hn3 hp
theorem held_three (h : held buf off0 s n n0 tot r prev off bc) (hw : zstdgo.window buf2 off bc b) (hs : zstdgo.same buf buf2) (hb : b &&& 3 = 3) (hprev : prev = true) (h0 : 0 ≤ off.toInt)
    (hm : bc.toNat ≤ 21 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hn : n.toNat ≤ n0.toNat) (hn' : n0.toNat ≤ 10000) (hb' : bc.toNat ≤ 1000000) :
    held buf off0 s n (n0 + 3) tot r prev off (bc + 2) := h.map fun q => zstdgo.follows_three q hw hs hb hprev h0 hm hn hn' hb'
theorem held_last (h : held buf off0 s n n0 tot r prev off bc) (hw : zstdgo.window buf2 off bc b) (hs : zstdgo.same buf buf2) (hb : ¬ b &&& 3 = 3) (hprev : prev = true) (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt)
    (hm : bc.toNat ≤ 21 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hn : n.toNat ≤ n0.toNat) (hn3 : n0.toNat ≤ 10000) (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + bc.toNat + 2) :
    held buf off0 s n (n0 + conv (b &&& 3)) tot r false off' bc' := h.map fun q => zstdgo.follows_last q hw hs hb hprev h0 h0' hm hn hn3 hp
theorem held_moved (h : held buf off0 s n n0 tot r prev off bc) (h0 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt) (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + bc.toNat) :
    held buf off0 s n n0 tot r prev off' bc' := h.map fun q => zstdgo.follows_moved q h0 h0' hp
theorem succ16 (h : n.toNat < 65535) : (n + 1).toNat = n.toNat + 1 := by rw [UInt16.toNat_add]; simp; omega
theorem held_zero (h : held buf off0 s n n0 tot r prev off bc) {i : Nat} (hi : n.toNat ≤ 255 → i = n.toNat) (hu : ∀ k : Nat, s'.norm.data[k]! = if k = i then 0 else s.norm.data[k]!)
    (hs : s'.norm.data.size = s.norm.data.size) (hl : s'.actualTableLog = s.actualTableLog) (hn : n.toNat < n0.toNat) (h255 : n0.toNat ≤ 255) (hz : s.norm.data.size = 256) : held buf off0 s' (n + 1) n0 tot r prev off bc := by
  have e := succ16 (n := n) (by omega)
  refine ⟨fun _ => ?_, fun q => by omega⟩
  obtain ⟨a, c⟩ := h.1 (by omega)
  exact ⟨zstdgo.use_filled hu a hs (by omega) (hi (by omega)) (by decide) (by simp), zstdgo.follows_zero (s' := nu s') c (hi (by omega)) hu hs hl hn (by show _ < s.norm.data.size; omega)⟩
theorem few_long (h : held buf off0 s n n0 tot r prev off bc) (h1 : 1 < r.toInt) (hn : n.toNat ≤ n0.toNat) (h5 : 5 ≤ s.actualTableLog.toNat) (h0 : 0 ≤ off0.toInt) (hk : off0.toInt ≤ buf.data.size) (bad : 256 ≤ n0.toNat) : few buf off0 := by
  by_cases q : n.toNat ≤ 256
  · obtain ⟨a, p1, p2, -⟩ := h.1 q
    have a1 : s.norm.data.size = 256 := a.1
    refine No.few (Follows.no (l := nb buf) nb_lt (by rw [nb_len]; omega) (by rw [nb_len]; exact p1) h5 p2 (.inr (.inl ⟨?_, by omega⟩)))
    simp; omega
  · exact h.2 (by omega)
/-- One more probability. -/
theorem held_number (h : held buf off0 s n n0 tot r prev0 off1 bc) (hprev0 : prev0 = false) (hn0 : n.toNat = n0.toNat) {k : Nat} (hw : zstdgo.Win buf2 off k b) (hb : zstdgo.same buf buf2)
    (hp0 : 8 * off.toInt + k = 8 * off1.toInt + bc.toNat) (h0 : 0 ≤ off1.toInt) {c : Int32} {m : UInt64} (hg : zstdgo.Got b r c m) (h1 : 1 < r.toInt) (h00 : 0 ≤ off.toInt) (h0' : 0 ≤ off'.toInt)
    {i : Nat} (hi : n.toNat ≤ 255 → i = n.toNat) {v : Int16} (hu : ∀ k : Nat, s'.norm.data[k]! = if k = i then v else s.norm.data[k]!) (hv : v.toInt = c.toInt - 1) (hc : 0 ≤ c.toInt)
    (hs : s'.norm.data.size = s.norm.data.size) (hl : s'.actualTableLog = s.actualTableLog) (h5 : 5 ≤ s.actualTableLog.toNat) (hs' : s.norm.data.size = 256) (hn' : n.toNat ≤ 1000)
    (hr : r'.toInt = r.toInt - if c.toInt = 0 then 1 else c.toInt - 1) (ht' : tot'.toInt = tot.toInt + if c.toInt = 0 then 1 else c.toInt - 1) (hr' : 0 ≤ r'.toInt)
    (hm : k ≤ 22 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hp : 8 * off'.toInt + bc'.toNat = 8 * off.toInt + k + m.toNat)
    (hprev : prev = decide (c - 1 = 0)) (hc1 : (c - 1).toInt = c.toInt - 1) (h0f : 0 ≤ off0.toInt) (hk : off0.toInt ≤ buf.data.size) : held buf off0 s' (n + 1) (n + 1) tot' r' prev off' bc' := by
  have e := succ16 (n := n) (by omega)
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, f⟩ := h.1 (by omega)
    refine ⟨zstdgo.use_filled hu a hs (by omega) (hi (by omega)) (by omega) (by rw [ht', hv]; split <;> split <;> omega), ?_⟩
    exact zstdgo.follows_number (s := nu s) (s' := nu s') f hprev0 hn0 hw hb hp0 h0 hg h1 h00 h0' (hi (by omega)) hu hv hs hl (by show _ < s.norm.data.size; omega) hs' hr ht' hr' hm hp hprev hc1
  · by_cases q' : n.toNat ≤ 256
    · exact few_long h h1 (by omega) h5 h0f hk (by omega)
    · exact h.2 (by omega)

/-! ## The end -/
theorem held_log (h : held buf off0 s n n0 tot r prev off bc) (hn : n.toNat ≤ 256) (hr : r.toInt = 1) (h9 : (s.actualTableLog.toNat : Int) ≤ 9) : tot = if s.actualTableLog.toNat < 32 then (1 : Int32) <<< Int32.ofNat s.actualTableLog.toNat else 0 := by
  obtain rfl : r = 1 := Int32.toInt_inj.1 hr
  exact zstdgo.total_eq (s := nu s) (h.1 hn).2 h9
theorem held_valid (h : held buf off0 s n n0 tot r prev off bc) (hn : n.toNat ≤ 256) (hr : r.toInt = 1) (h5 : 5 ≤ s.actualTableLog.toNat) (h9 : (s.actualTableLog.toNat : Int) ≤ 9)
    (en : s'.symbolLen = n) (el : s'.actualTableLog = s.actualTableLog) (es : s'.norm = s.norm) : valid s' := by
  have g := zstdgo.valid_of_filled (h.1 hn).1 h5 (by omega) (held_log h hn hr h9)
  unfold valid
  rw [en, el, es]
  exact ⟨g.2.2.2.1, g.2.2.1, zstdgo.Valid_of g⟩
theorem held_read (h : held buf off0 s n n tot r prev off bc) (hn : n.toNat ≤ 256) (hr : r.toInt = 1) (h5 : 5 ≤ s.actualTableLog.toNat) (h9 : s.actualTableLog.toNat ≤ 9) (h0 : 0 ≤ off0.toInt) (h0' : 0 ≤ off.toInt)
    (hk : off0.toInt ≤ buf.data.size) (en : s'.symbolLen = n) (el : s'.actualTableLog = s.actualTableLog) (es : s'.norm = s.norm) (hp : off'.toInt = off.toInt + (bc.toNat + 7) / 8) : read buf off0 s' off' :=
  zstdgo.read_of (s := nu s) (s' := nu s') (h.1 hn).2 hr h5 h9 h0 h0' hk en el es hp
/-- The two bits after the ones make more than 255 codes. -/
theorem few_last (bad : 255 < (n0.toNat + b.toNat % 4 % 65536) % 65536) (hb : ¬ b &&& 3 = 3) (hw : zstdgo.window buf2 off bc b) (h : held buf off0 s n n0 tot r true off bc) (hs : zstdgo.same buf buf2) (h1 : 1 < r.toInt)
    (h0 : 0 ≤ off.toInt) (hm : bc.toNat ≤ 21 ∨ (buf2.data.size : Int) - off.toInt ≤ 5) (hn : n.toNat ≤ n0.toNat) (hn3 : n0.toNat ≤ 10000) (hc : bc.toNat ≤ 1000000) (h5 : 5 ≤ s.actualTableLog.toNat) (h0f : 0 ≤ off0.toInt)
    (hk : off0.toInt ≤ buf.data.size) : few buf off0 := by
  have e : (n0 + conv (b &&& 3)).toNat = (n0.toNat + b.toNat % 4 % 65536) % 65536 := by simp only [UInt16.toNat_add, zstdgo.conv_uint32_uint16, zstdgo.and3, Nat.reducePow]
  have c2 : (bc + 2).toNat = bc.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  exact few_long (held_last (bc' := bc + 2) h hw hs hb rfl h0 h0 hm hn hn3 (by omega)) h1 (by omega) h5 h0f hk (by omega)
theorem few_one (h : held buf off0 s n n tot r prev off bc) (hr : r.toInt = 1) (h5 : 5 ≤ s.actualTableLog.toNat) (h9 : s.actualTableLog.toNat ≤ 9) (h0 : 0 ≤ off0.toInt) (h0' : 0 ≤ off.toInt)
    (hk : off0.toInt ≤ buf.data.size) (bad : n.toNat ≤ 1) : few buf off0 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := (h.1 (by omega)).2
  have : prev = false := by cases prev with | false => rfl | true => have := p4 rfl; omega
  subst this
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil, hr] at p1
  exact (Follows.read (l := nb buf) nb_lt (by rw [nb_len]; omega) (by rw [nb_len]; exact p1) ⟨h5, h9⟩ p2 p5 rfl).few (by simp; omega)
theorem few_over (h : held buf off0 s n n0 tot r prev off bc) (bad : 256 < n.toNat) : few buf off0 := h.2 bad
theorem few_bits (h : held buf off0 s n n0 tot r prev off bc) (hb : zstdgo.same buf buf2) (hn : n.toNat ≤ 256) (hr : r.toInt = 1) (h5 : 5 ≤ s.actualTableLog.toNat) (h0 : 0 ≤ off0.toInt) (h0' : 0 ≤ off.toInt)
    (hk : off0.toInt ≤ buf.data.size) (bad : (buf2.data.size : Int) - off.toInt ≤ 4 ∧ 24 < bc.toNat) : few buf off0 := by
  cases hb
  obtain ⟨p1, p2, p3, p4, p5⟩ := (h.1 hn).2
  refine No.few (Follows.no (l := nb buf) nb_lt (by rw [nb_len]; omega) (by rw [nb_len]; exact p1) h5 p2 (.inr (.inr ⟨by omega, ?_, by rw [nb_len]; omega⟩)))
  cases prev with | false => rfl | true => have := p4 rfl; omega
theorem use_low6 (h : zstdgo.word buf off w) (l : low6 buf off) : (conv ((w &&& 15) + 5) : UInt64).toNat ≤ 6 ∧ (conv ((w &&& 15) + 5) : UInt64).toNat ≤ 9 := by
  have h' : w.toNat = Huff.stream (nb buf) / 2 ^ (8 * off.toInt.toNat) % 2 ^ 32 := h
  have l' : Huff.stream (nb buf) / 2 ^ (8 * off.toInt.toNat) % 16 ≤ 1 := l
  have e : (w &&& 15).toNat = w.toNat % 16 := zstdgo.and15 w
  rw [conv_uint32_uint64, UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega

/-! ## The loop over 16 ones -/
theorem spins_start (h : off.toInt + 5 < buf.data.size ∨ b.toNat = b.toNat) : spins n n buf off b := by unfold spins; omega
theorem spins_next {off2 : Int64} (h : spins n n0 buf off b) (hb : b &&& 65535 = 65535) (h0 : 0 ≤ off.toInt) (c : off.toInt + 5 < buf.data.size) (e : off2.toInt = off.toInt + 2) (hn : n.toNat ≤ 1000) (hs : (buf.data.size : Int) ≤ 127) (hq : buf2.data.size = buf.data.size) {b' : UInt32} :
    spins n (n0 + 24) buf2 off2 b' := by
  unfold spins at *
  rw [ite_eq_left c] at h
  have : (n0 + 24).toNat = n0.toNat + 24 := by rw [UInt16.toNat_add]; simp; omega
  omega
theorem spins_stay (h : spins n n0 buf off b) (hb : b &&& 65535 = 65535) (h0 : 0 ≤ off.toInt) (c : ¬ off.toInt + 5 < buf.data.size) (hn : n.toNat ≤ 1000) (hs : (buf.data.size : Int) ≤ 127) (hk : off.toInt ≤ buf.data.size) :
    spins n (n0 + 24) buf off (b >>> 16) ∧ (b >>> 16).toNat < b.toNat := by
  unfold spins at *
  have m : b.toNat % 65536 = 65535 := by rw [← zstdgo.and65535, hb]; rfl
  have e : (b >>> 16).toNat = b.toNat / 65536 := by rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have lt := b.toNat_lt
  rw [ite_eq_right c, ite_eq_right (by omega)] at h
  rw [ite_eq_right c, e]
  have : (n0 + 24).toNat = n0.toNat + 24 := by have : n0.toNat ≤ 60000 := (by split at h <;> omega); rw [UInt16.toNat_add]; simp; omega
  refine ⟨?_, by omega⟩
  split at h <;> split <;> (try split) <;> omega
theorem spins_le (h : spins n n0 buf off b) (h0 : 0 ≤ off.toInt) (hs : off.toInt ≤ 127) : n0.toNat ≤ n.toNat + 1572 := by
  unfold spins at h; split at h <;> (try split at h) <;> (try split at h) <;> omega
/-! ## The form in which the proof meets some of it -/
theorem use_left {b b' : byteReader} {k : Nat} (h : b'.off.toInt = b.off.toInt + (k : Int)) (hs : (b'.b.data.size : Int) = b.b.data.size)
    (h0 : 0 ≤ b.off.toInt) (h1 : (4 : Int) ≤ b.b.data.size - b.off.toInt - k) : 4 ≤ (b'.b.data.size : Int) - b'.off.toInt ∧ 0 ≤ b'.off.toInt := by omega
theorem use_gap {b : byteReader} (h2 : 4 ≤ (b.b.data.size : Int) - b.off.toInt) (h1 : 0 ≤ b.off.toInt) (h3 : (b.b.data.size : Int) ≤ 127) :
    ((conv ((8 : Int64) * (b.b.len - 4 - b.off)) : UInt64).toNat : Int) = 8 * (b.b.data.size - 4 - b.off.toInt) ∧ (b.b.len - 4).toInt = b.b.data.size - 4 := by
  have e8 : (8 : Int64).toInt = 8 := rfl
  have e4 : (4 : Int64).toInt = 4 := rfl
  have a : (b.b.len - 4).toInt = b.b.data.size - 4 := by rw [Int64.toInt_sub, Slice.toInt_len, e4, Int.bmod_eq_of_le] <;> simp only [Slice.size] <;> omega
  have d : (b.b.len - 4 - b.off).toInt = b.b.data.size - 4 - b.off.toInt := by rw [Int64.toInt_sub, a, Int.bmod_eq_of_le] <;> omega
  have c : ((8 : Int64) * (b.b.len - 4 - b.off)).toInt = 8 * (b.b.data.size - 4 - b.off.toInt) := by rw [Int64.toInt_mul, d, e8, Int.bmod_eq_of_le] <;> omega
  refine ⟨?_, a⟩
  rw [zstdgo.use_conv (by omega), c]
theorem use_ones (h : b &&& 65535 = 65535) : (b >>> 16).toNat < b.toNat := by
  have m : b.toNat % 65536 = 65535 := by rw [← zstdgo.and65535, h]; rfl
  have e : (b >>> 16).toNat = b.toNat / 65536 := by rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  omega
theorem use_step {c r : Int32} {m : UInt64} (_ : zstdgo.Got b r c m) (hc : 0 ≤ c.toInt) (h : c.toInt ≤ r.toInt) {tot : Int32} (h3 : tot.toInt + r.toInt ≤ 65) (h1 : 1 < r.toInt) (h2 : 0 ≤ tot.toInt) :
    (c - 1).toInt = c.toInt - 1 ∧ (r + (c - 1)).toInt = r.toInt + (c.toInt - 1) ∧ (r - (c - 1)).toInt = r.toInt - (c.toInt - 1) ∧
      (tot - (c - 1)).toInt = tot.toInt - (c.toInt - 1) ∧ (tot + (c - 1)).toInt = tot.toInt + (c.toInt - 1) ∧ (conv (c - 1) : Int16).toInt = c.toInt - 1 :=
  zstdgo.use_step ⟨hc, h⟩ (by omega) h1 h2
theorem start_le {k : UInt64} (h : k.toNat ≤ 6) : ((if k.toNat < 32 then (1 : Int32) <<< Int32.ofNat k.toNat else 0) + 1).toInt ≤ 65 := by
  have : ∀ n, n ≤ 6 → ((if n < 32 then (1 : Int32) <<< Int32.ofNat n else 0) + 1).toInt ≤ 65 := by decide
  exact this _ h
/-- The loop over 16 ones ends: `advance` leaves less, whatever is loaded then. -/
theorem ones_less {x y : UInt32} {a c : Int} (h : a + 1 ≤ c) (h0 : 0 ≤ a) : (a * 4294967296 + (x.toNat : Int)).toNat < (c * 4294967296 + (y.toNat : Int)).toNat := by have := x.toNat_lt; omega
/-- `b.off+int(bitCount>>3)`, and a check of it that Go makes with `||`. -/
theorem off_add {o : Int64} {c : UInt64} (h0 : 0 ≤ o.toInt) (h : o.toInt ≤ 1000) : (o + conv (c >>> 3)).toInt = o.toInt + c.toNat / 8 := by
  have := c.toNat_lt
  rw [Int64.toInt_add, zstdgo.conv_shr3, Int.bmod_eq_of_le] <;> omega
theorem true_dec {p : Prop} [Decidable p] : (true = decide p) = p := by simp
theorem false_dec {p : Prop} [Decidable p] : (false = decide p) = ¬ p := by simp
theorem use_room {p : Prop} {a : Int} (h : a ≤ 320 ∨ p ∧ a ≤ 321) (hp : ¬ p) : a ≤ 320 := h.resolve_right fun q => hp q.1
/-- A run of zeros can go on after a count of 0, so the bound is one higher there. -/
theorem room_left {d : Int32} {a : Int} (h : a ≤ 321) (h' : ¬ d.toInt = 0 → a ≤ 320) : a ≤ 320 ∨ d = 0 ∧ a ≤ 321 :=
  if e : d.toInt = 0 then .inr ⟨Int32.toInt_inj.1 e, h⟩ else .inl (h' e)
theorem few_sum (h : ¬ r = 1) (h1 : 1 ≤ r.toInt) (h2 : r.toInt ≤ 1) : few buf off := absurd (Int32.toInt_inj.1 (by show r.toInt = 1; omega)) h
variable {d v : Scratch} {l : UInt8} {o : Slice Int16}
theorem apart_refl : apart d d := ⟨rfl, rfl⟩
theorem apart.log (h : apart d v) : apart d { v with actualTableLog := l } := h
theorem apart.len (h : apart d v) : apart d { v with symbolLen := n } := h
theorem apart.nums (h : apart d v) : apart d { v with norm := o } := h
end fsego
