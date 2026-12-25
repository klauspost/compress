import huffgo.huffgo_gen
import Bridge.Tac
open Go2Lean Std.WP
set_option experimental.vcgen true
namespace huffgo

/-! Go's operations as arithmetic. -/
theorem conv8_64 (x : UInt8) : (conv x : UInt64).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
theorem conv32_64 (x : UInt32) : (conv x : UInt64).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
theorem conv8_32 (x : UInt8) : (conv x : UInt32).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
theorem conv32_8 (x : UInt32) : (conv x : UInt8).toNat = x.toNat % 256 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; omega
theorem conv16_8 (x : UInt16) : (conv x : UInt8).toNat = x.toNat % 256 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; omega
theorem conv64_16 (x : UInt64) : (conv x : UInt16).toNat = x.toNat % 65536 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]; omega
theorem conv16_i (x : UInt16) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem conv64_i {x : UInt64} (h : x.toNat < 2 ^ 63) : (conv x : Int64).toInt = x.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem shl (x : UInt64) (n : Nat) (h : n < 64) : (x <<< UInt64.ofNat n).toNat = x.toNat * 2 ^ n % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
theorem shr (x : UInt64) (n : Nat) (h : n < 64) : (x >>> UInt64.ofNat n).toNat = x.toNat / 2 ^ n := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
theorem and63 (x : UInt8) : (x &&& 63).toNat = x.toNat % 64 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

/-- The bytes of a slice. -/
abbrev nb (s : Slice UInt8) : List Nat := s.data.toList.map (·.toNat)
theorem nb_len {s : Slice UInt8} : (nb s).length = s.data.size := by simp
theorem nb_lt {s : Slice UInt8} : ∀ b ∈ nb s, b < 256 := by
  intro b hb; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb; exact x.toNat_lt
theorem nb_get {s : Slice UInt8} {i : Nat} (h : i < s.data.size) : (nb s).getD i 0 = (s.data[i]!).toNat := by
  simp [List.getD_eq_getElem?_getD, h]
open Zstd.Huff
/-- The fields of Go's reader. -/
abbrev rd (b : bitReaderShifted) : Rd := ⟨b.off.toNat, b.bitsRead.toNat, b.value.toNat⟩
theorem sub8 {a : UInt8} {k : Nat} (hk : k < 256) (h : k ≤ a.toNat) : (a - UInt8.ofNat k).toNat = a.toNat - k := by
  rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]; exact h), UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
theorem sub64 {a : UInt64} {k : Nat} (hk : k < 256) (h : k ≤ a.toNat) : (a - UInt64.ofNat k).toNat = a.toNat - k := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact h), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem small8 {a : UInt8} {k : Nat} (hk : k < 256) : a < UInt8.ofNat k ↔ a.toNat < k := by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
theorem small64 {a : UInt64} {k : Nat} (hk : k < 256) : UInt64.ofNat k < a ↔ k < a.toNat := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- `value |= x << ((bitsRead - 8k) & 63)`, with `k` bytes `x` from just below the window. -/
theorem within_load {b : bitReaderShifted} {k : Nat} {x : UInt64} (h : within b b.«in») (h1 : k ≤ b.off.toNat) (h2 : 8 * k ≤ b.bitsRead.toNat) (h0 : 0 < k) (h5 : k ≤ 8)
    (hx : x.toNat = stream (nb b.«in») / 2 ^ (8 * (b.off.toNat - k)) % 2 ^ (8 * k)) :
    within { «in» := b.«in», off := b.off - UInt64.ofNat k, value := b.value ||| if (b.bitsRead - UInt8.ofNat (8 * k) &&& 63).toNat < 64 then x <<< UInt64.ofNat (b.bitsRead - UInt8.ofNat (8 * k) &&& 63).toNat else 0, bitsRead := b.bitsRead - UInt8.ofNat (8 * k) } b.«in» ∧
    same b { «in» := b.«in», off := b.off - UInt64.ofNat k, value := b.value ||| if (b.bitsRead - UInt8.ofNat (8 * k) &&& 63).toNat < 64 then x <<< UInt64.ofNat (b.bitsRead - UInt8.ofNat (8 * k) &&& 63).toNat else 0, bitsRead := b.bitsRead - UInt8.ofNat (8 * k) } := by
  have hb := h.2.bits; dsimp only at hb
  have s8 := sub8 (a := b.bitsRead) (k := 8 * k) (by omega) h2
  have s64 := sub64 (a := b.off) (k := k) (by omega) h1
  have m : (b.bitsRead - UInt8.ofNat (8 * k) &&& 63).toNat = b.bitsRead.toNat - 8 * k := by rw [and63, s8]; omega
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have := h.2.load h1 h2 hx
    dsimp only
    rw [m, ite_eq_left (by omega), s8, s64, UInt64.toNat_or, shl _ _ (by omega)]
    exact this
  · show Rd.at _ = Rd.at _
    simp only [Rd.at, s8, s64]; omega

theorem fill4 {b : bitReaderShifted} {x : UInt32} (h1 : 4 < b.off) (h2 : ¬ b.bitsRead < 32) (hx : loaded32 b.«in» (b.off - 4) x) (h : within b b.«in») :
    within { «in» := b.«in», off := b.off - 4, value := b.value ||| if (b.bitsRead - 32 &&& 63).toNat < 64 then conv x <<< UInt64.ofNat (b.bitsRead - 32 &&& 63).toNat else 0, bitsRead := b.bitsRead - 32 } b.«in» ∧
    same b { «in» := b.«in», off := b.off - 4, value := b.value ||| if (b.bitsRead - 32 &&& 63).toNat < 64 then conv x <<< UInt64.ofNat (b.bitsRead - 32 &&& 63).toNat else 0, bitsRead := b.bitsRead - 32 } := by
  have h1 := (small64 (k := 4) (by decide)).1 h1
  have h2 : ¬ b.bitsRead.toNat < 32 := fun q => h2 ((small8 (k := 32) (by decide)).2 q)
  refine within_load (k := 4) h (by omega) (by omega) (by decide) (by decide) ?_
  rw [conv32_64]; have hx : _ = _ := hx
  rw [hx, show (b.off - 4).toNat = b.off.toNat - 4 from sub64 (k := 4) (by decide) (by omega)]
/-- A step of the loop for the last 4 bytes. -/
theorem fill1 {b c : bitReaderShifted} (h : filling b c) (h0 : 0 < c.off) (hs : c.off.toNat ≤ c.«in».data.size) :
    filling b { «in» := c.«in», off := c.off - 1, value := c.value ||| if (c.bitsRead - 8 &&& 63).toNat < 64 then conv c.«in».data[(conv (c.off - 1) : Int64).toInt.toNat]! <<< UInt64.ofNat (c.bitsRead - 8 &&& 63).toNat else 0, bitsRead := c.bitsRead - 8 } := by
  obtain ⟨e, a1, a2, a3, a4, a5, a6⟩ := h
  have h0 : 0 < c.off.toNat := (small64 (k := 0) (by decide)).1 h0
  have s8 : (c.bitsRead - 8).toNat = _ := sub8 (a := c.bitsRead) (k := 8) (by decide) (by omega)
  have s64 : (c.off - 1).toNat = _ := sub64 (a := c.off) (k := 1) (by decide) (by omega)
  refine ⟨e, a1, a2, ?_, ?_, fun q => ?_, fun q => ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · have := congrArg UInt64.toNat q; dsimp only at this; omega
  · refine (within_load (k := 1) (a6 q) (by omega) (by omega) (by decide) (by decide) ?_).1
    rw [conv8_64, stream_byte nb_lt, nb_get (by omega), conv64_i (by omega), s64, Int.toNat_natCast]
theorem in_len {b : bitReaderShifted} (h : within b b.«in» ∨ (b.off.toNat : Int) = 0) : b.off.toNat ≤ b.«in».data.size := by
  rcases h with h | h
  · have := h.2.off; rwa [List.length_map, Array.length_toList] at this
  · omega
theorem fill_first {b : bitReaderShifted} (h1 : ¬ 4 < b.off) (h2 : ¬ b.bitsRead < 32) : filling b b := by
  have h1 : ¬ 4 < b.off.toNat := fun q => h1 ((small64 (k := 4) (by decide)).2 q)
  have h2 : ¬ b.bitsRead.toNat < 32 := fun q => h2 ((small8 (k := 32) (by decide)).2 q)
  exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => rfl, id⟩
theorem fill_last {b c : bitReaderShifted} (h : filling b c) (h0 : ¬ 0 < c.off) : (c.off.toNat : Int) = 0 ∧ ((b.off.toNat : Int) = 0 → c = b) ∧ (within b b.«in» → within c c.«in» ∧ same b c) := by
  have h0 : ¬ 0 < c.off.toNat := fun q => h0 ((small64 (k := 0) (by decide)).2 q)
  obtain ⟨e, a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨by omega, fun q => a5 (UInt64.toNat_inj.1 (by omega)), fun q => ⟨a6 q, ?_⟩⟩
  have := q.2.bits; dsimp only at this
  show Rd.at _ = Rd.at _
  simp only [Rd.at]; omega
theorem fill_index {b c : bitReaderShifted} (h : filling b c) (h0 : 0 < c.off) (hb : within b b.«in» ∨ (b.off.toNat : Int) = 0) :
    c.off.toNat ≤ c.«in».data.size ∧ (conv (c.off - 1) : Int64).toInt = c.off.toNat - 1 := by
  have hs := in_len hb
  have h0 : 0 < c.off.toNat := (small64 (k := 0) (by decide)).1 h0
  obtain ⟨e, a1, a2, a3, -⟩ := h
  have s64 : (c.off - 1).toNat = _ := sub64 (a := c.off) (k := 1) (by decide) (by omega)
  refine ⟨by rw [e]; omega, ?_⟩
  rw [conv64_i (by omega), s64]; omega

theorem len8 : ∀ i : Fin 256, i.val ≠ 0 → (conv ((0 : Int64) + conv (Go2Lean.Bits.len8tab.data[i.val]!) - 1) : UInt32).toNat = Nat.log2 i.val := by decide +kernel
theorem conv8_i (x : UInt8) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem idx32 {v : UInt32} (h : v.toNat < 256) : (conv (conv v : UInt8) : Int64).toInt = v.toNat := by rw [conv8_i, conv32_8]; omega

theorem last_of {s : Slice UInt8} (h : 0 < s.data.size) : (nb s).getLastD 0 = (s.data[s.data.size - 1]!).toNat := by
  have : s.data.size - 1 < s.data.size := by omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp [this]
theorem last_none {s : Slice UInt8} (h : s.data.size = 0) : bad s := by
  have : s.data = #[] := Array.eq_empty_of_size_eq_zero h
  simp [bad, this]
theorem size_lt (s : Slice UInt8) : s.data.size < 2 ^ 63 := s.size_lt
theorem len_int (s : Slice UInt8) : s.len.toInt = s.data.size := Slice.toInt_len s
theorem last_index {s : Slice UInt8} (h : 0 < s.data.size) : (s.len - 1).toInt = s.data.size - 1 := by
  have := size_lt s; have := len_int s
  rw [Int64.toInt_sub, this, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
theorem conv_len (s : Slice UInt8) : (conv s.len : UInt64).toNat = s.data.size := by
  have := size_lt s; have := len_int s
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, this, UInt64.ofInt]; simp; omega

/-- The empty reader that `init` starts from. -/
theorem within_new (s : Slice UInt8) : within { «in» := s, off := conv s.len, bitsRead := 64 } s := by
  refine ⟨rfl, ?_⟩
  have := Rd.Ok.zero (src := nb s) (o := s.data.size) (by simp)
  dsimp only; rw [conv_len]; exact this
theorem at_new (s : Slice UInt8) : Rd.at (rd { «in» := s, off := conv s.len, bitsRead := 64 }) = 8 * s.data.size := by
  simp only [Rd.at, conv_len]; exact Nat.add_sub_cancel ..
/-- The end of `init`. -/
theorem started_of {s : Slice UInt8} {b c : bitReaderShifted} {n : UInt32} (h : within b s) (ha : Rd.at (rd b) = 8 * s.data.size) (h0 : 0 < s.data.size)
    (hf : b.off.toNat = 0 ∨ b.bitsRead.toNat ≤ 32) (hw : 8 ≤ b.off.toNat → b.off.toNat + 8 ≤ s.data.size ∧ b.bitsRead.toNat = 0)
    (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) n) (hc : advanced b c (8 - conv n)) : within c s ∧ started c s := by
  have e : (s.len - 1).toInt.toNat = s.data.size - 1 := by rw [last_index h0]; omega
  rw [e] at hl hn
  have hn : n.toNat = _ := hn
  rw [conv8_32] at hn
  generalize hx : s.data[s.data.size - 1]! = x at *
  have x0 : x.toNat ≠ 0 := fun q => hl (UInt8.toNat_inj.1 q)
  have hn7 : n.toNat < 8 := by rw [hn]; exact (Nat.log2_lt x0).2 x.toNat_lt
  have k : (8 - conv n : UInt8).toNat = 8 - n.toNat := by
    have q : (conv n : UInt8).toNat = n.toNat := by rw [conv32_8]; omega
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, q]; exact Nat.le_of_lt hn7), q]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hb := h.2.bits; dsimp only at hb
  simp only [Rd.at] at ha
  have hb' : b.bitsRead.toNat + (8 - n.toNat) ≤ 64 := by omega
  have cb : c.bitsRead.toNat = b.bitsRead.toNat + (8 - n.toNat) := by rw [c3, UInt8.toNat_add, k]; omega
  have cv := c4 (by omega)
  rw [k] at cv
  refine ⟨⟨by rw [c1]; exact h.1, ?_⟩, ?_, fun q => ?_⟩
  · have := h.2.advance hb'
    rw [cb, cv, c2]; exact this
  · show Rd.at (rd c) = 8 * ((nb s).length - 1) + Nat.log2 ((nb s).getLastD 0)
    rw [last_of h0, hx, ← hn, nb_len]
    simp only [Rd.at, cb, c2]; omega
  · rw [c2] at q ⊢; have := hw q; omega
/-- After one `fill`, or two. -/
theorem filled_one {s : Slice UInt8} {b : bitReaderShifted}
    (w : within { «in» := s, off := conv s.len, bitsRead := 64 } s → within b b.«in» ∧ same { «in» := s, off := conv s.len, bitsRead := 64 } b) :
    within b b.«in» ∧ Rd.at (rd b) = 8 * s.data.size := by
  obtain ⟨a, e⟩ := w (within_new s)
  exact ⟨a, e.symm.trans (at_new s)⟩
theorem started_short {s : Slice UInt8} {b1 b c : bitReaderShifted} {n : UInt32} (h0 : 0 < s.data.size) (h8 : s.data.size < 8) (e1 : eq b1.«in» s) (e : eq b.«in» b1.«in»)
    (w1 : within { «in» := s, off := conv s.len, bitsRead := 64 } s → within b1 b1.«in» ∧ same { «in» := s, off := conv s.len, bitsRead := 64 } b1)
    (w : within b1 b1.«in» → within b b.«in» ∧ same b1 b) (hf : (b.off.toNat : Int) = 0 ∨ (b.bitsRead.toNat : Int) ≤ 32)
    (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) n) (hc : advanced b c (8 - conv n)) : within c s ∧ started c s := by
  obtain ⟨a, q⟩ := filled_one w1
  obtain ⟨a', q'⟩ := w a
  have e : b.«in» = s := Eq.trans e e1
  rw [e] at a'
  have := a'.2.off; rw [nb_len] at this; dsimp only at this
  exact started_of a' (Eq.trans q'.symm q) h0 (by omega) (fun _ => by omega) hl hn hc
theorem started_long {s : Slice UInt8} {b c : bitReaderShifted} {n : UInt32} (h8 : 8 ≤ s.data.size) (h : within b s) (hb : (b.bitsRead.toNat : Int) = 0)
    (ho : (b.off.toNat : Int) = (conv s.len : UInt64).toNat - 8)
    (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) n) (hc : advanced b c (8 - conv n)) : within c s ∧ started c s := by
  rw [conv_len] at ho
  exact started_of h (by simp only [Rd.at]; omega) (by omega) (by omega) (fun _ => by omega) hl hn hc
theorem not_bad {s : Slice UInt8} (h : 0 < s.data.size) (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) : ¬ bad s := by
  intro q
  have e : (s.len - 1).toInt.toNat = s.data.size - 1 := by rw [last_index h]; omega
  rw [e] at hl
  exact hl (UInt8.toNat_inj.1 ((last_of h).symm.trans q))
theorem byte_ne {x : UInt8} (h : ¬ x = 0) : ¬ ((conv x : UInt32).toNat : Int) = 0 := by
  rw [conv8_32]; exact fun q => h (UInt8.toNat_inj.1 (Int.ofNat.inj q))
theorem byte_lt (x : UInt8) : ((conv x : UInt32).toNat : Int) < 256 := by rw [conv8_32]; have := x.toNat_lt; omega

/-! `Decompress1X`. -/
abbrev tb (d : Decoder) : Table := ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩
theorem left_at {b : bitReaderShifted} {n : UInt64} (h : left b n) (hb : b.bitsRead.toNat ≤ 64) (ho : b.off.toNat < 2 ^ 60) : n.toNat = Rd.at (rd b) := by
  have h : n.toNat = _ := h
  rw [h]; simp only [Rd.at]; omega
theorem started_window {b : bitReaderShifted} {s : Slice UInt8} (h : within b s) (hs : started b s) (h8 : (8 : Int) ≤ b.off.toNat) :
    b.«in» = s ∧ b.off.toNat + 8 ≤ s.data.size ∧ (b.bitsRead.toNat : Int) ≤ 8 := by
  have := hs.2 (by omega); exact ⟨h.1, this.1, by omega⟩
theorem going_start {d : Decoder} {src dst : Slice UInt8} {b : bitReaderShifted} {n : UInt64} {room : Int64} (h : within b src) (hs : started b src) (hl : left b n)
    (hsrc : (src.data.size : Int) < 281474976710656) (hr : 0 ≤ room.toInt) (hd : dst.data.size = 0) : going d src b dst n room := by
  have e : nb dst = [] := List.eq_nil_of_length_eq_zero (by rw [nb_len, hd])
  have hb := h.2.bits; have ho := h.2.off; rw [nb_len] at ho; dsimp only at hb ho
  refine ⟨by omega, ?_⟩
  show Going (tb d) (nb src) (nb b.«in») (rd b) (nb dst) n.toNat
  rw [h.1, e]
  exact Going.start h.2 hs.1 (left_at hl hb (by omega))
theorem nb_take {a b : Slice UInt8} {k : Nat} (hs : a.data.size = k) (hk : k ≤ b.data.size) (h : ∀ i, i < a.data.size → a.data[i]! = b.data[i]!) : nb a = (nb b).take k := by
  apply List.ext_getElem
  · rw [nb_len, List.length_take, nb_len]; omega
  · intro i h1 h2
    rw [nb_len] at h1
    have := h i h1
    rw [getElem!_pos a.data i h1, getElem!_pos b.data i (by omega)] at this
    simp [this]
theorem going_loop {d : Decoder} {src dst0 dst1 dst : Slice UInt8} {b1 b2 b : bitReaderShifted} {k : Int64} {n : UInt64} {room : Int64} (h : within b1 src) (hs : started b1 src) (hw : same b1 b2)
    (e2 : eq b2.«in» b1.«in») (e : eq b.«in» b2.«in») (hf : full b2 b2.«in») (hl : looped d b2 b dst0 dst1 k) (hn : left b n)
    (hsrc : (src.data.size : Int) < 281474976710656) (hr : (dst0.data.size : Int) = room.toInt)
    (hd : (dst.data.size : Int) = k.toInt - Int64.toInt 0) (hc : ∀ i, i < dst.data.size → dst.data[i]! = dst1.data[(Int64.toInt 0).toNat + i]!) : going d src b dst n room := by
  obtain ⟨k0, l⟩ := hl
  have z : Int64.toInt 0 = 0 := rfl
  have e1 : b2.«in» = src := Eq.trans e2 h.1
  have ei : b.«in» = src := Eq.trans e e1
  rw [e1] at l
  have hk := l.size; simp only [List.length_map, Array.length_toList] at hk
  have ho := l.reader.off; have hb := l.reader.few; rw [nb_len] at ho; dsimp only at ho hb
  refine ⟨by omega, ?_⟩
  show Going (tb d) (nb src) (nb b.«in») (rd b) (nb dst) n.toNat
  rw [ei, nb_take (a := dst) (b := dst1) (k := k.toInt.toNat) (by omega) (by omega) (fun i hi => by rw [hc i hi, z]; simp)]
  exact Going.loop (r := rd b2) (Eq.trans hw.symm hs.1) l (by rw [nb_len]; omega) (left_at hn (by omega) (by omega))
theorem looped_len {d : Decoder} {b c : bitReaderShifted} {x y : Slice UInt8} {k : Int64} (h : looped d b c x y k) : Int64.toInt 0 ≤ k.toInt ∧ k.toInt ≤ y.data.size := by
  obtain ⟨k0, l⟩ := h
  have hk := l.size; simp only [List.length_map, Array.length_toList] at hk
  have z : Int64.toInt 0 = 0 := rfl
  omega
theorem going_fill {d : Decoder} {src dst : Slice UInt8} {b : bitReaderShifted} {n : UInt64} {room : Int64} (h : going d src b dst n room) : within b b.«in» ∨ (b.off.toNat : Int) = 0 := by
  obtain ⟨-, h⟩ := h
  cases h with
  | good s ok => refine .inl ⟨rfl, ?_⟩; show Rd.Ok _ (nb b.«in»); rw [show nb b.«in» = nb src from s]; exact ok
  | over h => right; dsimp only at h; omega
theorem mask {x : UInt16} : (conv (x &&& 2047) : Int64).toInt = (x.toNat % 2048 : Nat) := by
  rw [conv16_i, UInt16.toNat_and]; exact congrArg _ (Nat.and_two_pow_sub_one_eq_mod _ 11)
theorem mask_lt {d : Decoder} (h : valid d) {x : UInt16} : 0 ≤ (conv (x &&& 2047) : Int64).toInt ∧ (conv (x &&& 2047) : Int64).toInt < d.dt.single.data.size := by
  have := h.2; rw [mask]; omega
theorem nb_push {a b : Slice UInt8} {x : UInt8} (hs : b.data.size = a.data.size + 1) (h : ∀ k : Nat, b.data[k]! = if k = a.data.size then x else a.data[k]!) :
    nb b = nb a ++ [x.toNat] := by
  apply List.ext_getElem
  · rw [List.length_append, nb_len, nb_len, hs]; rfl
  · intro i h1 h2
    rw [nb_len] at h1
    have := h i
    rw [getElem!_pos b.data i h1] at this
    by_cases q : i = a.data.size
    · rw [ite_eq_left q] at this; subst q; simp [this]
    · rw [ite_eq_right q, getElem!_pos a.data i (by omega)] at this
      simp [this, List.getElem_append, show i < a.data.size by omega]
/-- `fill` keeps the place. `S` is the stream. -/
theorem filled {T : Table} {S out : List Nat} {b b' : bitReaderShifted} {n : Nat} (g : Going T S (nb b.«in») (rd b) out n)
    (e : eq b'.«in» b.«in») (f0 : (b.off.toNat : Int) = 0 → eqr b' b) (f1 : within b b.«in» → within b' b'.«in» ∧ same b b') : Going T S (nb b'.«in») (rd b') out n := by
  rw [show b'.«in» = b.«in» from e]
  cases g with
  | good s ok at' l ho =>
    obtain ⟨w, q⟩ := f1 ⟨rfl, by show Rd.Ok _ (nb b.«in»); rw [s]; exact ok⟩
    have w2 : Rd.Ok _ (nb b'.«in») := w.2
    rw [show b'.«in» = b.«in» from e, s] at w2
    exact .good s w2 (Eq.trans q.symm at') (Eq.trans l q) ho
  | over h l i hi m bad =>
    have : b' = b := f0 (by dsimp only at h; omega)
    rw [this]; exact .over h l i hi m bad
/-- One symbol, after `fill`. -/
theorem turn {d : Decoder} {S out : List Nat} {b c : bitReaderShifted} {n : UInt64} {x : UInt16} (hv : valid d) (g : Going (tb d) S (nb b.«in») (rd b) out n.toNat) (h0 : 0 < n)
    (hl : out.length < 2 ^ 48) (hf : (b.off.toNat : Int) = 0 ∨ (b.bitsRead.toNat : Int) ≤ 32) (hx : peeked b.value d.actualTableLog x)
    (ha : advanced b c (conv d.dt.single.data[(conv (x &&& 2047) : Int64).toInt.toNat]!.entry)) :
    Going (tb d) S (nb c.«in») (rd c) (out ++ [(conv (d.dt.single.data[(conv (x &&& 2047) : Int64).toInt.toNat]!.entry >>> 8) : UInt8).toNat])
      (n - conv (conv d.dt.single.data[(conv (x &&& 2047) : Int64).toInt.toNat]!.entry : UInt8)).toNat := by
  have hT := hv.1; have hL := hT.log; dsimp only at hL
  have hx := hx (by omega) (by omega)
  have lt : x.toNat < 2 ^ d.actualTableLog.toNat := by
    rw [hx, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show d.actualTableLog.toNat + (64 - d.actualTableLog.toNat) = 64 by omega]; exact b.value.toNat_lt
  have l11 : 2 ^ d.actualTableLog.toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hL.2
  have hi : (conv (x &&& 2047) : Int64).toInt.toNat = x.toNat := by rw [mask]; omega
  rw [hi] at ha ⊢
  generalize hy : d.dt.single.data[x.toNat]!.entry = y at *
  have he : y.toNat = (tb d).entry x.toNat := by
    have := hv.2
    rw [← hy]; simp [List.getD_eq_getElem?_getD, show x.toNat < d.dt.single.data.size by omega]
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have hb8 : (conv y : UInt8).toNat = y.toNat % 256 := conv16_8 y
  have hn : 0 < n.toNat := (small64 (k := 0) (by decide)).1 h0
  have hpv : (conv (y >>> 8) : UInt8).toNat = y.toNat / 256 := by
    rw [conv16_8, UInt16.toNat_shiftRight]
    show y.toNat >>> 8 % 256 = _
    rw [Nat.shiftRight_eq_div_pow]; have := y.toNat_lt; omega
  rw [a1, hpv]
  show Going _ _ _ ⟨c.off.toNat, _, _⟩ _ _
  rw [a2]
  refine g.step hT hn (by omega) hl n.toNat_lt (e := y.toNat) (by rw [he, hx]) b.value.toNat_lt (fun q => ?_) (fun q => ?_) ?_ rfl
  · rw [a3, UInt8.toNat_add, hb8]; omega
  · rw [a4 (by rw [hb8]; exact q), hb8]
  · rw [UInt64.toNat_sub, conv8_64, hb8]
    have := n.toNat_lt; omega
theorem going_filled {d : Decoder} {src dst : Slice UInt8} {b b' : bitReaderShifted} {n : UInt64} {room : Int64} (h : going d src b dst n room)
    (e : eq b'.«in» b.«in») (f0 : (b.off.toNat : Int) = 0 → eqr b' b) (f1 : within b b.«in» → within b' b'.«in» ∧ same b b') : going d src b' dst n room :=
  ⟨h.1, filled (T := tb d) (S := nb src) (out := nb dst) h.2 e f0 f1⟩
theorem going_step {d : Decoder} {src dst dst' : Slice UInt8} {b b' c : bitReaderShifted} {n : UInt64} {room : Int64} {x : UInt16} (hv : valid d) (h : going d src b dst n room) (h0 : 0 < n)
    (hr : room.toInt < 281474976710656) (hlt : dst.data.size < room.toInt)
    (e : eq b'.«in» b.«in») (hf : (b'.off.toNat : Int) = 0 ∨ (b'.bitsRead.toNat : Int) ≤ 32) (f0 : (b.off.toNat : Int) = 0 → eqr b' b) (f1 : within b b.«in» → within b' b'.«in» ∧ same b b')
    (hx : peeked b'.value d.actualTableLog x) (ha : advanced b' c (conv d.dt.single.data[(conv (x &&& 2047) : Int64).toInt.toNat]!.entry))
    (hs : dst'.data.size = dst.data.size + 1)
    (hp : ∀ k : Nat, dst'.data[k]! = if k = dst.data.size then conv (d.dt.single.data[(conv (x &&& 2047) : Int64).toInt.toNat]!.entry >>> 8) else dst.data[k]!) :
    going d src c dst' (n - conv (conv d.dt.single.data[(conv (x &&& 2047) : Int64).toInt.toNat]!.entry : UInt8)) room := by
  refine ⟨by omega, ?_⟩
  show Going (tb d) (nb src) (nb c.«in») (rd c) (nb dst') _
  rw [nb_push hs hp]
  exact turn hv (going_filled h e f0 f1).2 h0 (by rw [nb_len]; omega) hf hx ha
theorem going_done {d : Decoder} {src dst : Slice UInt8} {b : bitReaderShifted} {n : UInt64} {room : Int64} (h : going d src b dst n room) (h0 : ¬ 0 < n)
    (hr : room.toInt < 281474976710656) : (dst.data.size : Int) ≤ room.toInt ∧ decodes d src dst ∧ done' b := by
  obtain ⟨r, g⟩ := h
  have : n.toNat = 0 := by have : ¬ 0 < n.toNat := fun q => h0 ((small64 (k := 0) (by decide)).2 q); omega
  rw [this] at g
  obtain ⟨a, o, c⟩ := g.done (by simp; omega)
  dsimp only at o c
  exact ⟨r, a, by rw [o, c], by omega⟩
theorem going_full {d : Decoder} {src dst : Slice UInt8} {b : bitReaderShifted} {n : UInt64} {room : Int64} (h : going d src b dst n room) (h0 : 0 < n)
    (hr : room.toInt ≤ dst.data.size) : nothing d src room := by
  intro all q
  have := h.2.full ((small64 (k := 0) (by decide)).1 h0) q
  simp at this; omega
theorem ready {b : bitReaderShifted} {s : Slice UInt8} (h : within b s) (hs : started b s) (h8 : (8 : Int) ≤ b.off.toNat) :
    within b b.«in» ∧ (b.bitsRead.toNat : Int) ≤ 8 ∧ inside b.off 8 b.«in» := by
  obtain ⟨e, a, c⟩ := started_window h hs h8
  exact ⟨by rw [e]; exact h, c, by rw [e]; exact a⟩
theorem no_table {d : Decoder} (h : valid d) : ¬ d.dt.single.len = 0 := by
  intro q
  have := congrArg Int64.toInt q
  rw [Slice.toInt_len, Slice.size_eq, h.2] at this; exact absurd this (by decide)
theorem slice_empty {a : Slice UInt8} (h : (a.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) : a.data.size = 0 := by
  have z : Int64.toInt 0 = 0 := rfl
  omega
theorem less {a b : Slice UInt8} {room : Int64} {m : Nat} (h : a.data.size = b.data.size + 1) (hr : ¬ room ≤ b.len) (hm : (room.toInt - b.data.size).toNat = m) :
    (room.toInt - a.data.size).toNat < m ∧ (b.data.size : Int) < room.toInt := by
  rw [Int64.le_iff_toInt_le, Slice.toInt_len, Slice.size_eq] at hr; omega
theorem more {b : Slice UInt8} {room : Int64} (hr : room ≤ b.len) : room.toInt ≤ b.data.size := by rwa [Int64.le_iff_toInt_le, Slice.toInt_len] at hr
theorem push_ok {b : Slice UInt8} {room : Int64} (hr : ¬ room ≤ b.len) (h : room.toInt < 281474976710656) : b.data.size + 1 < 9223372036854775808 ∧ (b.data.size : Int) < room.toInt := by
  rw [Int64.le_iff_toInt_le, Slice.toInt_len, Slice.size_eq] at hr; omega
theorem log_le {x : UInt8} : (x ≤ 4 → (x.toNat : Int) ≤ 4) ∧ (x ≤ 8 → (x.toNat : Int) ≤ 8) := by
  constructor <;> intro h <;> rw [UInt8.le_iff_toNat_le] at h <;> exact Int.ofNat_le.2 h
theorem log_11 {d : Decoder} (h : valid d) : (d.actualTableLog.toNat : Int) ≤ 11 := Int.ofNat_le.2 h.1.log.2
theorem err_some {a : Option Go2Lean.Err} (h : ¬ a.isSome = true) : a = none := by cases a <;> simp_all
theorem ret_err {a : Option Go2Lean.Err} {P : Prop} (h : ¬ a = none) (f : ¬ a = none → P) : P := f h
/-- `close` returns no error after the last symbol. -/
theorem close_ok {d : Decoder} {src dst : Slice UInt8} {b : bitReaderShifted} {n : UInt64} {room : Int64} {a : Option Go2Lean.Err} {P : Prop} (h : going d src b dst n room) (h0 : ¬ 0 < n)
    (hr : room.toInt < 281474976710656) (f : done' b → a = none) (ha : ¬ a = none) : P := absurd (f (going_done h h0 hr).2.2) ha
end huffgo
