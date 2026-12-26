import fsego.lemmas
import Bridge.Load
import Bridge.StreamFacts
/-! fse's `bitReader`. -/
open Go2Lean Std.WP Bridge
set_option linter.unusedVariables false
namespace fsego
open Zstd.Input
open Zstd.Dec (Bits)
abbrev bs (b : bitReader) : Bits := ⟨b.value.toNat, b.off.toNat, b.bitsRead.toNat⟩
variable {b c : bitReader} {n : UInt8}
theorem ne32 (h : ¬ b.bitsRead < 32) : 32 ≤ b.bitsRead.toNat := Nat.not_lt.1 fun q => h ((small8 (k := 32) (by decide)).2 q)
theorem lt32 (h : b.bitsRead < 32) : b.bitsRead.toNat < 32 := (small8 (k := 32) (by decide)).1 h
theorem reads_off (h : reads b) : b.off.toNat ≤ b.«in».data.size := by have := h.cursor; rwa [nb_len] at this
theorem off_lt (h : reads b) : b.off.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt (reads_off h) (size_lt _)
/-- `getBitsFast`. -/
theorem got_fast (h1 : (1 : Int) ≤ n.toNat) (h2 : (n.toNat : Int) ≤ 16) (hu : (b.bitsRead.toNat : Int) < 64) (h : reads b) (k : can b n) :
    got b { «in» := b.«in», off := b.off, value := b.value, bitsRead := b.bitsRead + n } n
      (conv (if (64 - n &&& 63).toNat < 64 then (if (b.bitsRead &&& 63).toNat < 64 then b.value <<< UInt64.ofNat (b.bitsRead &&& 63).toNat else 0) >>> UInt64.ofNat (64 - n &&& 63).toNat else 0)) := by
  have e : (64 - n &&& 63).toNat = 64 - n.toNat := by
    rw [and63, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; show n.toNat ≤ 64; omega)]
    show (64 - n.toNat) % 64 = _; omega
  have u := and63 b.bitsRead
  have v : _ = value n.toNat _ := shifts_value (r := bs b) h (n := n.toNat) (by omega) (by omega) (by dsimp only; omega) k
  have lt := value_lt (n := n.toNat) (bs := below (Zstd.Huff.stream (nb b.«in»)) (bs b).at)
  have : 2 ^ n.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨rfl, ?_, fun _ => by dsimp only; rw [UInt8.toNat_add]; omega, fun h => by omega⟩
  rw [e, ite_eq_left (by omega), ite_eq_left (by omega), u, conv64_16, shr _ _ (by omega), shl _ _ (by omega), show b.bitsRead.toNat % 64 = b.bitsRead.toNat by omega]
  dsimp only at v; rw [v]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt this)
theorem got_none (h : reads b) (k : can b n) (z : n = 0 ∨ 64 ≤ b.bitsRead) : got b b n 0 := by
  have z : n.toNat = 0 ∨ 64 ≤ b.bitsRead.toNat := z.imp (fun q => by rw [q]; rfl) fun q => (UInt8.le_iff_toNat_le (a := 64) (b := b.bitsRead)).1 q
  have u := h.used; have k : _ ∨ _ := k; dsimp only at u
  refine ⟨rfl, ?_, fun q => by omega, fun _ => rfl⟩
  show 0 = _
  by_cases a : n.toNat = 0
  · rw [a]; exact (value_zero _).symm
  · have p : (bs b).at = 0 := by show 8 * b.off.toNat + 64 - b.bitsRead.toNat = 0; omega
    rw [p, value_short (Nat.zero_le _), Nat.pow_zero, Nat.mod_one, Nat.zero_mul]
/-- `fillFast`, and the first half of `fill`. -/
theorem filled_self (h : reads b) (q : b.bitsRead < 32) : filled b b := ⟨rfl, h, rfl, .inr (by have := lt32 q; omega), by omega, .inl ⟨rfl, lt32 q⟩⟩
theorem or_shift {x : UInt64} {y : UInt64} {k : Nat} (hk : k < 64) : (x <<< UInt64.ofNat k ||| y).toNat = x.toNat * 2 ^ k % 2 ^ 64 ||| y.toNat := by rw [UInt64.toNat_or, shl _ _ hk]
theorem back_int (h : reads b) (h4 : (4 : Int) ≤ b.off.toNat) : (conv (b.off - 4) : Int64).toInt = b.off.toNat - 4 := by
  have := off_lt h
  have e : (b.off - 4).toNat = b.off.toNat - 4 := sub64 (k := 4) (by decide) (by omega)
  rw [conv64_i (by omega), e]; omega
theorem filled_four {s d : Slice UInt8} (h : reads b) (q : ¬ b.bitsRead < 32) (h4 : (4 : Int) ≤ b.off.toNat)
    (hs : (s.data.size : Int) = Int64.toInt b.«in».len - (conv (b.off - 4) : Int64).toInt ∧ ∀ k : Nat, k < s.data.size → s.data[k]! = b.«in».data[(conv (b.off - 4) : Int64).toInt.toNat + k]!)
    (hd : (d.data.size : Int) = Int64.toInt 4 - Int64.toInt 0 ∧ ∀ k : Nat, k < d.data.size → d.data[k]! = s.data[(Int64.toInt 0).toNat + k]!) :
    filled b { «in» := b.«in», off := b.off - 4, value := b.value <<< 32 ||| conv ((conv d.data[(Int64.toInt 0).toNat]! : UInt32) ||| (conv d.data[(Int64.toInt 1).toNat]! : UInt32) <<< 8 ||| (conv d.data[(Int64.toInt 2).toNat]! : UInt32) <<< 16 |||
      (conv d.data[(Int64.toInt 3).toNat]! : UInt32) <<< 24), bitsRead := b.bitsRead - 32 } := by
  have a := back_int h h4; have o := reads_off h; have q := ne32 q
  rw [a, len_int] at hs; rw [show ((b.off.toNat : Int) - 4).toNat = b.off.toNat - 4 by omega] at hs
  have w := word_bytes (s := b.«in») (o := b.off.toNat - 4) (by omega) (by omega) hs.2 hd
  have e : (b.off - 4).toNat = b.off.toNat - 4 := sub64 (k := 4) (by decide) (by omega)
  have g : (b.bitsRead - 32).toNat = _ := sub8 (a := b.bitsRead) (k := 32) (by decide) (by omega)
  have u := h.used; have v := h.value; dsimp only at u v
  refine ⟨rfl, ⟨?_, by rw [nb_len]; dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, .inr (by dsimp only; omega), by dsimp only; omega, .inr (.inr (by dsimp only; omega))⟩
  show (b.value <<< UInt64.ofNat 32 ||| conv _).toNat = _
  rw [or_shift (by decide), conv32_64, w, v]; dsimp only; rw [e]
  exact Zstd.Dec.load (k := 4) (by decide) (by omega)
theorem four_of (h : 4 < b.off) : (4 : Int) ≤ b.off.toNat := by have := (small64 (k := 4) (by decide)).1 h; omega
/-- The other half: a loop. -/
theorem filling_first (h : reads b) (q : ¬ b.bitsRead < 32) (h4 : ¬ 4 < b.off) : filling b b := by
  have h4 : ¬ 4 < b.off.toNat := fun x => h4 ((small64 (k := 4) (by decide)).2 x)
  exact ⟨rfl, h.value, Nat.le_refl _, by omega, reads_off h, ne32 q, h.used, by omega⟩
theorem pos_of (h : 0 < c.off) : 0 < c.off.toNat := (small64 (k := 0) (by decide)).1 h
theorem one_int (h : filling b c) (h0 : 0 < c.off) : (conv (c.off - 1) : Int64).toInt = c.off.toNat - 1 ∧ (c.off - 1).toNat = c.off.toNat - 1 := by
  have h0 := pos_of h0; have := h.2.2.1; have := h.2.2.2.1
  have e : (c.off - 1).toNat = c.off.toNat - 1 := sub64 (k := 1) (by decide) (by omega)
  exact ⟨by rw [conv64_i (by omega), e]; omega, e⟩
theorem one_idx (h : filling b c) (h0 : 0 < c.off) : 0 ≤ (conv (c.off - 1) : Int64).toInt ∧ (conv (c.off - 1) : Int64).toInt < c.«in».data.size := by
  have a := (one_int h h0).1; have h0 := pos_of h0; obtain ⟨e, -, l, -, m, -⟩ := h
  rw [e]; omega
theorem one_less {m : Nat} (h : filling b c) (h0 : 0 < c.off) (e : (((some c).getD default).off.toNat : Int).toNat = m) : ((c.off - 1).toNat : Int).toNat < m := by
  subst e; show _ < (c.off.toNat : Int).toNat
  have := (one_int h h0).2; have := pos_of h0; omega
theorem filling_next (h : filling b c) (h0 : 0 < c.off) :
    filling b { «in» := c.«in», off := c.off - 1, value := c.value <<< 8 ||| conv c.«in».data[(conv (c.off - 1) : Int64).toInt.toNat]!, bitsRead := c.bitsRead - 8 } := by
  obtain ⟨a1, a2⟩ := one_int h h0; have i := one_idx h h0; have p := pos_of h0
  obtain ⟨e, v, l, m, s, u, t, z⟩ := h
  have g : (c.bitsRead - 8).toNat = _ := sub8 (a := c.bitsRead) (k := 8) (by decide) (by omega)
  refine ⟨e, ?_, by dsimp only; omega, m, s, u, t, by dsimp only; omega⟩
  show (c.value <<< UInt64.ofNat 8 ||| conv _).toNat = _
  rw [or_shift (by decide), conv8_64, v, ← nb_get (by omega), ← Zstd.Huff.stream_byte nb_lt, show (conv (c.off - 1) : Int64).toInt.toNat = (c.off - 1).toNat by omega, e]
  exact Zstd.Dec.load (k := 1) (by decide) (by omega)
theorem filling_last (h : filling b c) (h0 : ¬ 0 < c.off) : filled b c := by
  have h0 : ¬ 0 < c.off.toNat := fun q => h0 ((small64 (k := 0) (by decide)).2 q)
  obtain ⟨e, v, l, m, s, u, t, z⟩ := h
  exact ⟨e, ⟨v, by dsimp only; omega, .inr (by dsimp only; omega)⟩, by omega, .inl (by omega), by omega, .inr (.inl (by omega))⟩
theorem n_pos (h : ¬ n = 0) : (1 : Int) ≤ n.toNat := Int.ofNat_le.2 (Nat.pos_of_ne_zero fun e => h (UInt8.toNat_inj.1 e))
theorem used_lt (h : ¬ decide (64 ≤ b.bitsRead) = true) : (b.bitsRead.toNat : Int) < 64 := by
  have : ¬ 64 ≤ b.bitsRead.toNat := fun q => h (decide_eq_true ((UInt8.le_iff_toNat_le (a := 64) (b := b.bitsRead)).2 q)); omega
theorem back_ok (h : reads b) (h4 : (4 : Int) ≤ b.off.toNat) : 0 ≤ (conv (b.off - 4) : Int64).toInt ∧ (conv (b.off - 4) : Int64).toInt ≤ Int64.toInt b.«in».len := by
  have := reads_off h; rw [back_int h h4, len_int]; omega
theorem len_le (s : Slice UInt8) : Int64.toInt s.len ≤ s.data.size := by rw [len_int]; exact Int.le_refl _
theorem back_four {s : Slice UInt8} (h : reads b) (h4 : (4 : Int) ≤ b.off.toNat) (hs : (s.data.size : Int) = Int64.toInt b.«in».len - (conv (b.off - 4) : Int64).toInt) : Int64.toInt 4 ≤ s.data.size := by
  have := reads_off h; rw [back_int h h4, len_int] at hs; rw [hs]; show (4 : Int) ≤ _; omega
theorem four_idx {s : Slice UInt8} {k : Int64} (h : (s.data.size : Int) = Int64.toInt 4 - Int64.toInt 0) (hk : 0 ≤ k.toInt ∧ k.toInt < 4) : 0 ≤ k.toInt ∧ k.toInt < s.data.size := by rw [h]; exact hk
theorem ends_iff : (decide (b.off = 0) = true ∧ 64 ≤ b.bitsRead) ↔ 64 ≤ (b.bitsRead.toNat : Int) ∧ (b.off.toNat : Int) = 0 := by
  rw [decide_eq_true_iff, UInt8.le_iff_toNat_le, ← UInt64.toNat_inj]
  show _ = 0 ∧ 64 ≤ _ ↔ _; omega
theorem over_iff : 64 < b.bitsRead ↔ ¬ (b.bitsRead.toNat : Int) ≤ 64 := by rw [UInt8.lt_iff_toNat_lt]; show 64 < _ ↔ _; omega
/-- `init`. -/
theorem first_in (h8 : (8 : Int) ≤ b.off.toNat) (w : within b) : inside (b.off - 8) 8 b.«in» := by
  have w : _ ≤ _ := w
  have : (b.off - 8).toNat = b.off.toNat - 8 := sub64 (k := 8) (by decide) (by omega)
  show (b.off - 8).toNat + 8 ≤ _; omega
theorem first_of {v : UInt64} (h8 : (8 : Int) ≤ b.off.toNat) (w : within b) (hv : loaded64 b.«in» (b.off - 8) v) : first64 b { «in» := b.«in», off := b.off - 8, value := v } := by
  have w : _ ≤ _ := w
  have : (b.off - 8).toNat = b.off.toNat - 8 := sub64 (k := 8) (by decide) (by omega)
  exact ⟨rfl, ⟨hv, by rw [nb_len]; dsimp only; omega, .inl (Nat.zero_le _)⟩, by dsimp only; omega, rfl⟩
theorem filled_reads (h : filled b c) : reads c := by have := h.2.1; rwa [← h.1] at this
theorem empty_of {s : Slice UInt8} (h : s.len < 1) : empty s := by
  have h : s.len.toInt < 1 := Int64.lt_iff_toInt_lt.1 h
  rw [len_int] at h
  have : s.data = #[] := Array.eq_empty_of_size_eq_zero (by omega)
  simp [empty, this]
variable {s : Slice UInt8}
theorem size_pos (h : ¬ s.len < 1) : 0 < s.data.size := by
  have h : ¬ s.len.toInt < 1 := fun q => h (Int64.lt_iff_toInt_lt.2 q)
  rw [len_int] at h; omega
theorem last_ok (h : ¬ s.len < 1) : 0 ≤ (s.len - 1).toInt ∧ (s.len - 1).toInt < s.data.size := by have := size_pos h; rw [last_index this]; omega
theorem last_at (h : ¬ s.len < 1) : (nb s).getLastD 0 = (s.data[(s.len - 1).toInt.toNat]!).toNat := by
  have p := size_pos h
  rw [last_index p, show ((s.data.size : Int) - 1).toNat = s.data.size - 1 by omega]; exact last_of p
theorem empty_last (h : ¬ s.len < 1) (h0 : s.data[(s.len - 1).toInt.toNat]! = 0) : empty s := by
  show (nb s).getLastD 0 = 0
  rw [last_at h, h0]; rfl
theorem byte_ne {x : UInt8} (h : ¬ x = 0) : ¬ ((conv x : UInt32).toNat : Int) = 0 := by rw [conv8_32]; exact fun q => h (UInt8.toNat_inj.1 (Int.ofNat.inj q))
theorem byte_16 (x : UInt8) : ((conv x : UInt32).toNat : Int) < 65536 := by rw [conv8_32]; have := x.toNat_lt; omega
theorem len_off (s : Slice UInt8) : (conv s.len : UInt64).toNat = s.data.size := by
  have := size_lt s
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, len_int, UInt64.ofInt]; simp; omega
/-- The empty reader that `init` starts from. -/
theorem reads_new (s : Slice UInt8) : reads { «in» := s, off := conv s.len, value := 0, bitsRead := 64 } := by
  refine ⟨?_, by dsimp only; rw [len_off, nb_len]; omega, .inl (Nat.le_refl _)⟩
  show 0 = Zstd.Huff.stream (nb s) / 2 ^ (8 * (conv s.len : UInt64).toNat) % 2 ^ 64
  have := Zstd.Huff.stream_lt (l := nb s) nb_lt
  rw [nb_len] at this
  rw [len_off, Nat.div_eq_of_lt this]
theorem long_ok (h : 8 ≤ s.len) : (8 : Int) ≤ (conv s.len : UInt64).toNat := by
  have h : 8 ≤ s.len.toInt := Int64.le_iff_toInt_le.1 h
  rw [len_off]; rwa [len_int] at h
theorem within_new (s : Slice UInt8) : within { «in» := s, off := conv s.len, value := 0, bitsRead := 64 } := Nat.le_of_eq (len_off s)
theorem starts_of {m : UInt32} (e : b.«in» = s) (h : reads b) (hp : 8 * b.off.toNat + 64 = 8 * s.data.size + b.bitsRead.toNat) (hf : b.off.toNat = 0 ∧ b.bitsRead.toNat ≤ 56 ∨ b.bitsRead.toNat = 0)
    (h1 : ¬ s.len < 1) (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) m) :
    starts { «in» := b.«in», off := b.off, value := b.value, bitsRead := b.bitsRead + (8 - conv m) } s := by
  have hn : m.toNat = _ := hn
  have hg := last_at h1
  rw [conv8_32] at hn
  generalize s.data[(s.len - 1).toInt.toNat]! = x at *
  have x0 : x.toNat ≠ 0 := fun q => hl (UInt8.toNat_inj.1 q)
  have hn7 : m.toNat < 8 := by rw [hn]; exact (Nat.log2_lt x0).2 x.toNat_lt
  have k : (8 - conv m : UInt8).toNat = 8 - m.toNat := by
    have q : (conv m : UInt8).toNat = m.toNat := by rw [conv32_8]; omega
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, q]; exact Nat.le_of_lt hn7), q]; rfl
  have u := h.used; have v := h.value; have w := h.cursor; dsimp only at u v w; rw [e] at v w
  have cb : (b.bitsRead + (8 - conv m)).toNat = b.bitsRead.toNat + (8 - m.toNat) := by rw [UInt8.toNat_add, k]; omega
  refine ⟨e, ⟨v, w, .inl (by dsimp only; omega)⟩, by dsimp only; omega, by dsimp only; omega, ?_, by rw [show List.getLastD _ _ = _ from hg]; exact x0⟩
  show 8 * _ + 64 - (b.bitsRead + (8 - conv m)).toNat = 8 * ((nb s).length - 1) + Nat.log2 ((nb s).getLastD 0)
  have := size_pos h1
  rw [cb, hg, ← hn, nb_len]; dsimp only; omega
theorem starts_long {m : UInt32} (h : first64 { «in» := s, off := conv s.len, value := 0, bitsRead := 64 } b) (h1 : ¬ s.len < 1) (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0)
    (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) m) : starts { «in» := b.«in», off := b.off, value := b.value, bitsRead := b.bitsRead + (8 - conv m) } s := by
  obtain ⟨e, o, c, z⟩ := h
  dsimp only at e c o; rw [len_off] at c
  have z : b.bitsRead.toNat = 0 := by rw [z]; rfl
  exact starts_of e (show Bits.Ok _ (nb b.«in») by rw [e]; exact o) (by omega) (.inr z) h1 hl hn
theorem starts_short {m : UInt32} (h : filled { «in» := s, off := conv s.len, value := 0, bitsRead := 64 } b) (h' : filled b c) (h1 : ¬ s.len < 1) (h8 : ¬ 8 ≤ s.len) (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0)
    (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) m) : starts { «in» := c.«in», off := c.off, value := c.value, bitsRead := c.bitsRead + (8 - conv m) } s := by
  have r := filled_reads h'
  obtain ⟨e, -, p, a1, a2, a3⟩ := h
  obtain ⟨e', o', p', a1', a2', a3'⟩ := h'
  have q := size_pos h1
  have h8 : ¬ 8 ≤ s.len.toInt := fun q => h8 (Int64.le_iff_toInt_le.2 q)
  rw [len_int] at h8
  dsimp only at e p a1 a2 a3; rw [len_off] at p a2 a3
  have z : (64 : UInt8).toNat = 64 := rfl
  rw [z] at p a3
  exact starts_of (e'.trans e) r (by omega) (by omega) h1 hl hn
end fsego
