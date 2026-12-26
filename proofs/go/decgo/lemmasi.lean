import decgo.lemmas
import Bridge.Num
import Bridge.HuffLoop4
import Bridge.StartFacts
open Go2Lean Std.WP Bridge
namespace decgo
open Zstd.Dec (Bits)
/-! `bitReader`. -/
abbrev bs (b : bitReader) : Bits := ⟨b.value.toNat, b.cursor.toBitVec.toNat, b.bitsRead.toNat⟩
theorem cur {b : bitReader} (h : 0 ≤ b.cursor.toInt) : (b.cursor.toBitVec.toNat : Int) = b.cursor.toInt := nat_int h
theorem cur_sub {x : Int64} {k : Nat} (hk : k < 2 ^ 62) (h : k ≤ x.toInt) : (x - Int64.ofNat k).toInt = x.toInt - k ∧ ((x - Int64.ofNat k).toBitVec.toNat : Int) = x.toInt - k := by
  have e : (Int64.ofNat k).toInt = k := by rw [Int64.toInt_ofNat_of_lt (by omega)]
  have := x.toInt_lt
  have a : (x - Int64.ofNat k).toInt = x.toInt - k := by rw [Int64.toInt_sub, e, Int.bmod_eq_of_le] <;> omega
  exact ⟨a, by rw [nat_int (by omega), a]⟩
theorem reads_cur {b : bitReader} (h : reads b) : 0 ≤ b.cursor.toInt ∧ b.cursor.toInt ≤ b.«in».data.size := by
  have a := h.cursor; rw [nb_len] at a; dsimp only at a
  have := size_lt b.«in»
  rw [show b.cursor.toInt = b.cursor.toBitVec.toInt from rfl, BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem shifted_of {b : bitReader} {n : UInt8} (h1 : (1 : Int) ≤ n.toNat) (h2 : (n.toNat : Int) ≤ 32) :
    shifted b { «in» := b.«in», value := b.value, cursor := b.cursor, bitsRead := b.bitsRead + n } n
      (conv (if (64 - n &&& 63).toNat < 64 then (if (b.bitsRead &&& 63).toNat < 64 then b.value <<< UInt64.ofNat (b.bitsRead &&& 63).toNat else 0) >>> UInt64.ofNat (64 - n &&& 63).toNat else 0)) := by
  have e : (64 - n &&& 63).toNat = 64 - n.toNat := by
    rw [and63, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; show n.toNat ≤ 64; omega)]
    show (64 - n.toNat) % 64 = _; omega
  have u := and63 b.bitsRead
  have lt : ∀ x : UInt64, (x >>> UInt64.ofNat (64 - n.toNat)).toNat < 2 ^ n.toNat := fun x => by rw [shr _ _ (by omega)]; exact Zstd.Dec.shifts_lt x.toNat_lt (by omega)
  have c : ∀ x : UInt64, x.toNat < 2 ^ n.toNat → (conv x : UInt32).toNat = x.toNat := fun x h => by
    have : 2 ^ n.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; simp; omega
  rw [e, ite_eq_left (by omega), ite_eq_left (by omega), u]
  refine ⟨rfl, by rw [c _ (lt _)]; exact lt _, fun h => ?_⟩
  rw [c _ (lt _), shr _ _ (by omega), shl _ _ (by omega), show b.bitsRead.toNat % 64 = b.bitsRead.toNat by omega]
  exact Zstd.Dec.shifts (by omega) h
theorem conv32_i (x : UInt32) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem got_of {b c : bitReader} {n : UInt8} {r : UInt32} (hb : reads b) (hn : (n.toNat : Int) ≤ 32) (h : shifted b c n r) : got b c n (conv r) := by
  obtain ⟨rfl, a, q⟩ := h
  refine ⟨rfl, by rw [conv32_i]; omega, by rw [conv32_i]; exact_mod_cast a, fun h => ?_⟩
  have := hb.take h
  rw [conv32_i, Int.toNat_natCast, q h]
  refine this.trans (congrArg some (Prod.ext rfl ?_))
  have e : (b.bitsRead + n).toNat = b.bitsRead.toNat + n.toNat := by rw [UInt8.toNat_add]; omega
  show _ = 8 * _ + 64 - (b.bitsRead + n).toNat
  rw [e]
theorem got_zero {b : bitReader} (hb : reads b) : got b b 0 0 := by
  have z : (0 : UInt8).toNat = 0 := rfl
  refine ⟨by rw [show b.bitsRead + 0 = b.bitsRead from UInt8.toNat_inj.1 (by rw [UInt8.toNat_add]; have := b.bitsRead.toNat_lt; simp)], by decide, by decide, fun h => ?_⟩
  rw [z] at h ⊢
  refine (hb.take h).trans (congrArg some (Prod.ext ?_ rfl))
  show _ % 2 ^ 0 = _; rw [Nat.pow_zero, Nat.mod_one]; rfl

theorem first_of {b : bitReader} {v : UInt64} (hv : loaded64 b.«in» (b.cursor - 8) v) (h8 : 8 ≤ b.cursor.toInt) (hs : b.cursor.toInt ≤ b.«in».data.size) :
    first64 b { «in» := b.«in», value := v, cursor := b.cursor - 8 } := by
  have a := (cur_sub (x := b.cursor) (k := 8) (by decide) h8).2
  have a : ((b.cursor - 8).toBitVec.toNat : Int) = _ := a
  have c := cur (b := b) (by omega)
  refine ⟨rfl, ⟨hv, ?_, .inl (Nat.zero_le _)⟩, by dsimp only; omega, rfl⟩
  rw [nb_len]; dsimp only; omega
theorem filled_self {b : bitReader} (hb : reads b) (h : b.bitsRead < 32) : filled b b := by
  have h : b.bitsRead.toNat < 32 := (small8 (k := 32) (by decide)).1 h
  exact ⟨rfl, hb, rfl, .inr (by omega), .inl ⟨rfl, h⟩⟩
theorem or_shift {x : UInt64} {y : UInt64} {k : Nat} (hk : k < 64) : (x <<< UInt64.ofNat k ||| y).toNat = x.toNat * 2 ^ k % 2 ^ 64 ||| y.toNat := by rw [UInt64.toNat_or, shl _ _ hk]
theorem filled_four {b : bitReader} {v : UInt32} (hb : reads b) (h : ¬ b.bitsRead < 32) (h4 : 4 ≤ b.cursor.toInt) (hv : loaded32 b.«in» (b.cursor - 4) v) :
    filled b { «in» := b.«in», value := b.value <<< 32 ||| conv v, cursor := b.cursor - 4, bitsRead := b.bitsRead - 32 } := by
  have h : ¬ b.bitsRead.toNat < 32 := fun q => h ((small8 (k := 32) (by decide)).2 q)
  have a : ((b.cursor - 4).toBitVec.toNat : Int) = _ := (cur_sub (x := b.cursor) (k := 4) (by decide) h4).2
  have c := cur (b := b) (by omega)
  have s : (b.bitsRead - 32).toNat = _ := sub8 (a := b.bitsRead) (k := 32) (by decide) (by omega)
  have u := hb.used; have l := hb.cursor; have w := hb.value; dsimp only at u l w; rw [nb_len] at l
  have hv : _ = _ := hv
  refine ⟨rfl, ⟨?_, by rw [nb_len]; dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega, .inr (.inr (by dsimp only; omega))⟩
  show (b.value <<< UInt64.ofNat 32 ||| conv v).toNat = _
  rw [or_shift (by decide), conv32_64, hv, w]
  exact Zstd.Dec.load (k := 4) (by decide) (by omega)
theorem filling_first {b : bitReader} (hb : reads b) (h : ¬ b.bitsRead < 32) (h4 : ¬ 4 ≤ b.cursor.toInt) :
    filling b { «in» := b.«in», value := b.value, cursor := b.cursor, bitsRead := b.bitsRead - conv (8 * b.cursor) } := by
  have h : ¬ b.bitsRead.toNat < 32 := fun q => h ((small8 (k := 32) (by decide)).2 q)
  have n := (reads_cur hb).1
  have c := cur n
  have e : (conv (8 * b.cursor) : UInt8) = UInt8.ofNat (8 * b.cursor.toInt.toNat) := by
    have : (8 * b.cursor).toInt = 8 * b.cursor.toInt := by rw [Int64.toInt_mul, show Int64.toInt 8 = 8 from rfl, Int.bmod_eq_of_le] <;> omega
    simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, this, UInt8.ofInt]
    generalize b.cursor.toInt = z at *
    apply UInt8.toNat_inj.1; simp; omega
  refine ⟨rfl, hb.value, by dsimp only; omega, by omega, ?_⟩
  dsimp only; rw [e, sub8 (by omega) (by omega)]; omega
theorem filling_next {b c : bitReader} (h : filling b c) (h0 : 0 < c.cursor.toInt) (hs : c.cursor.toInt ≤ c.«in».data.size) :
    filling b { «in» := c.«in», value := c.value <<< 8 ||| conv c.«in».data[(c.cursor - 1).toInt.toNat]!, cursor := c.cursor - 1, bitsRead := c.bitsRead } := by
  obtain ⟨e, v, l, m, u⟩ := h
  have a := cur_sub (x := c.cursor) (k := 1) (by decide) h0
  have a1 : (c.cursor - 1).toInt = _ := a.1
  have a2 : ((c.cursor - 1).toBitVec.toNat : Int) = _ := a.2
  have q := cur (b := c) (by omega)
  refine ⟨e, ?_, by dsimp only; omega, m, u⟩
  show (c.value <<< UInt64.ofNat 8 ||| conv _).toNat = _
  rw [or_shift (by decide), conv8_64, v, ← nb_get (by omega), ← Zstd.Huff.stream_byte nb_lt, show (c.cursor - 1).toInt.toNat = (c.cursor - 1).toBitVec.toNat by omega, e]
  exact Zstd.Dec.load (k := 1) (by decide) (by omega)
theorem filling_last {b c : bitReader} (h : filling b c) (hn : 0 ≤ c.cursor.toInt) (h0 : ¬ 0 < c.cursor.toInt) : filled b c := by
  obtain ⟨e, v, l, m, u⟩ := h
  have q := cur hn
  exact ⟨e, ⟨v, by dsimp only; omega, .inr (by dsimp only; omega)⟩, by omega, .inl (by omega), .inr (.inl (by omega))⟩

/-! `init`. -/
theorem filled_reads {b c : bitReader} (h : filled b c) : reads c := by have := h.2.1; rwa [← h.1] at this
theorem empty_of {s : Slice UInt8} (h : (s.data.size : Int) < 1) : empty s := by
  have : s.data = #[] := Array.eq_empty_of_size_eq_zero (by omega)
  simp [empty, this]
theorem last_idx {s : Slice UInt8} (h : ¬ (s.data.size : Int) < 1) : (s.len - 1).toInt = s.data.size - 1 := last_index (by omega)
theorem empty_last {s : Slice UInt8} (h : ¬ (s.data.size : Int) < 1) (h0 : s.data[(s.len - 1).toInt.toNat]! = 0) : empty s := by
  rw [last_idx h, show ((s.data.size : Int) - 1).toNat = s.data.size - 1 by omega] at h0
  show (nb s).getLastD 0 = 0
  rw [last_of (by omega), h0]; rfl
theorem byte_ne {x : UInt8} (h : ¬ x = 0) : ¬ ((conv x : UInt32).toNat : Int) = 0 := by
  rw [conv8_32]; exact fun q => h (UInt8.toNat_inj.1 (Int.ofNat.inj q))
theorem byte_lt (x : UInt8) : ((conv x : UInt32).toNat : Int) < 256 := by rw [conv8_32]; have := x.toNat_lt; omega
theorem len_cur (s : Slice UInt8) : s.len.toBitVec.toNat = s.data.size := by
  have := nat_int (x := s.len) (by rw [len_int]; omega); rw [len_int] at this; omega
/-- The empty reader that `init` starts from. -/
theorem reads_new (s : Slice UInt8) : reads { «in» := s, cursor := s.len, bitsRead := 64 } := by
  refine ⟨?_, by dsimp only; rw [len_cur, nb_len]; omega, .inl (Nat.le_refl _)⟩
  show 0 = Zstd.Huff.stream (nb s) / 2 ^ (8 * s.len.toBitVec.toNat) % 2 ^ 64
  have := Zstd.Huff.stream_lt (l := nb s) nb_lt
  rw [nb_len] at this
  rw [len_cur, Nat.div_eq_of_lt this]
/-- The end of `init`. -/
theorem begins_of {s : Slice UInt8} {b : bitReader} {n : UInt32} (e : b.«in» = s) (h : reads b) (hp : 8 * b.cursor.toBitVec.toNat + 64 = 8 * s.data.size + b.bitsRead.toNat)
    (hf : b.cursor.toBitVec.toNat = 0 ∨ b.cursor.toBitVec.toNat + 8 ≤ s.data.size) (h1 : ¬ (s.data.size : Int) < 1)
    (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) n) :
    begins { «in» := b.«in», value := b.value, cursor := b.cursor, bitsRead := b.bitsRead + (8 - conv n) } s := by
  rw [last_idx h1, show ((s.data.size : Int) - 1).toNat = s.data.size - 1 by omega] at hl hn
  have hn : n.toNat = _ := hn
  rw [conv8_32] at hn
  have hg := last_of (s := s) (by omega)
  generalize s.data[s.data.size - 1]! = x at *
  have x0 : x.toNat ≠ 0 := fun q => hl (UInt8.toNat_inj.1 q)
  have hn7 : n.toNat < 8 := by rw [hn]; exact (Nat.log2_lt x0).2 x.toNat_lt
  have k : (8 - conv n : UInt8).toNat = 8 - n.toNat := by
    have q : (conv n : UInt8).toNat = n.toNat := by rw [conv32_8]; omega
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, q]; exact Nat.le_of_lt hn7), q]; rfl
  have u := h.used; have v := h.value; have w := h.cursor; dsimp only at u v w; rw [e] at v w
  have cb : (b.bitsRead + (8 - conv n)).toNat = b.bitsRead.toNat + (8 - n.toNat) := by rw [UInt8.toNat_add, k]; omega
  refine ⟨e, ⟨v, w, .inl (by dsimp only; omega)⟩, hf, by dsimp only; omega, ?_, by rw [show List.getLastD _ _ = _ from hg]; exact x0⟩
  show 8 * _ + 64 - (b.bitsRead + (8 - conv n)).toNat = 8 * ((nb s).length - 1) + Nat.log2 ((nb s).getLastD 0)
  rw [cb, hg, ← hn, nb_len]; dsimp only; omega
theorem begins_long {s : Slice UInt8} {b : bitReader} {n : UInt32} (h : first64 { «in» := s, cursor := s.len, bitsRead := 64 } b) (h1 : ¬ (s.data.size : Int) < 1)
    (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) n) :
    begins { «in» := b.«in», value := b.value, cursor := b.cursor, bitsRead := b.bitsRead + (8 - conv n) } s := by
  obtain ⟨e, o, c, z⟩ := h
  dsimp only at e c o; rw [len_cur] at c
  have z : b.bitsRead.toNat = 0 := by rw [z]; rfl
  exact begins_of e (show Bits.Ok _ (nb b.«in») by rw [e]; exact o) (by omega) (.inr (by omega)) h1 hl hn
theorem begins_short {s : Slice UInt8} {b c : bitReader} {n : UInt32} (h : filled { «in» := s, cursor := s.len, bitsRead := 64 } b) (h' : filled b c) (h1 : ¬ (s.data.size : Int) < 1) (h8 : ¬ 8 ≤ (s.data.size : Int))
    (hl : ¬ s.data[(s.len - 1).toInt.toNat]! = 0) (hn : log2 (conv s.data[(s.len - 1).toInt.toNat]!) n) :
    begins { «in» := c.«in», value := c.value, cursor := c.cursor, bitsRead := c.bitsRead + (8 - conv n) } s := by
  have r := filled_reads h'
  obtain ⟨e, -, p, a1, a2⟩ := h
  obtain ⟨e', -, p', a1', a2'⟩ := h'
  dsimp only at e p a1 a2; rw [len_cur] at p a2
  have z : (64 : UInt8).toNat = 64 := rfl
  rw [z] at p
  refine begins_of (e'.trans e) r (by omega) (.inl ?_) h1 hl hn
  have q : b.cursor.toBitVec.toNat = 0 ∨ b.cursor.toBitVec.toNat + 4 = s.data.size := by
    rcases a2 with a2 | a2
    · exact absurd a2.2 (by decide)
    · exact a2
  rcases a2' with ⟨rfl, a2'⟩ | a2' <;> omega
/-! `fseState.init`. -/
theorem words_log {dt : Slice decSymbol} {n : UInt8} (h : words dt n) : (n.toNat : Int) ≤ 32 := by have := h.1; omega
theorem got_index {dt : Slice decSymbol} {n : UInt8} {b c : bitReader} {r : Int64} (h : words dt n) (g : got b c n r) : 0 ≤ r.toInt ∧ r.toInt < dt.data.size :=
  ⟨g.2.1, by rw [h.2]; exact_mod_cast g.2.2.1⟩
theorem began_of {dt : Slice decSymbol} {n : UInt8} {b c d : bitReader} {r : Int64} (hb : reads b) (h100 : (b.bitsRead.toNat : Int) ≤ 100) (h : words dt n) (f : filled b c) (g : got c d n r) : began b d n dt dt.data[r.toInt.toNat]! := by
  obtain ⟨e, o, p, a1, a2⟩ := f
  obtain ⟨rfl, r0, r1, t⟩ := g
  have hn := h.1; have u := hb.used; have u' := o.used; have w := o.value; have w' := o.cursor; dsimp only at u u' w w'
  have a : c.cursor.toBitVec.toNat = 0 ∨ c.cursor.toBitVec.toNat = b.cursor.toBitVec.toNat ∨ c.cursor.toBitVec.toNat + 4 = b.cursor.toBitVec.toNat := by
    rcases a2 with ⟨rfl, -⟩ | a2 | a2
    · exact .inr (.inl rfl)
    · exact .inl a2
    · exact .inr (.inr a2)
  have k : c.bitsRead.toNat ≤ b.bitsRead.toNat ∧ (64 < b.bitsRead.toNat → c.bitsRead.toNat = b.bitsRead.toNat) := by omega
  have s : (c.bitsRead + n).toNat = c.bitsRead.toNat + n.toNat := by rw [UInt8.toNat_add]; omega
  have pa : (bs c).at = (bs b).at := by
    show 8 * c.cursor.toBitVec.toNat + 64 - c.bitsRead.toNat = 8 * b.cursor.toBitVec.toNat + 64 - b.bitsRead.toNat; omega
  refine ⟨e, ⟨w, w', by dsimp only; omega⟩, a, by dsimp only; omega, by dsimp only; omega, r.toInt.toNat, ?_, rfl, fun h6 => ?_⟩
  · have : r.toInt < ((2 ^ n.toNat : Nat) : Int) := by exact_mod_cast r1
    omega
  · rw [← show Zstd.Huff.stream (nb c.«in») = Zstd.Huff.stream (nb b.«in») by rw [e]]
    show Zstd.Seq.take _ (bs b).at _ = _
    rw [← pa]
    by_cases q : c.bitsRead.toNat + n.toNat ≤ 64
    · rw [ite_eq_left (by dsimp only; omega)]; exact t q
    · rw [ite_eq_right (by dsimp only; omega)]
      unfold Zstd.Seq.take
      exact if_neg (by show ¬ n.toNat ≤ 8 * c.cursor.toBitVec.toNat + 64 - c.bitsRead.toNat; omega)
theorem firsts_of {d : fseDecoder} {n : Int64} {dt : Slice decSymbol} (hs : (dt.data.size : Int) = n.toInt) (hn : n.toInt ≤ d.dt.data.size)
    (h : ∀ k : Nat, k < dt.data.size → dt.data[k]! = d.dt.data[(Int64.toInt 0).toNat + k]!) : firsts d n dt := by
  refine List.ext_getElem (by rw [List.length_take, Array.length_toList, Array.length_toList]; omega) fun i h1 h2 => ?_
  have h1 : i < dt.data.size := by simpa using h1
  have := h i h1
  rw [show (Int64.toInt 0).toNat + i = i by rw [show Int64.toInt 0 = 0 from rfl]; simp, getElem!_pos dt.data i h1, getElem!_pos d.dt.data i (by omega)] at this
  simpa using this
/-! `sequenceDec.init`. -/
theorem one_shl : ∀ k : Nat, k ≤ 9 → (if k < 64 then (1 : Int64) <<< Int64.ofNat k else 0).toInt = ((2 ^ k : Nat) : Int) := by decide
theorem shl_le {n : UInt8} (h : n.toNat ≤ 9) : 0 ≤ (if n.toNat < 64 then (1 : Int64) <<< Int64.ofNat n.toNat else 0).toInt ∧ (if n.toNat < 64 then (1 : Int64) <<< Int64.ofNat n.toNat else 0).toInt ≤ 512 := by
  rw [one_shl _ h]
  have : 2 ^ n.toNat ≤ 512 := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 this⟩
theorem words_of {n : UInt8} {dt : Slice decSymbol} (h : n.toNat ≤ 9) (hs : (dt.data.size : Int) = (if n.toNat < 64 then (1 : Int64) <<< Int64.ofNat n.toNat else 0).toInt) : words dt n := by
  rw [one_shl _ h] at hs; exact ⟨h, by omega⟩
theorem begun_of {s : sequenceDec} {x : fseState} {d : fseDecoder} {b c : bitReader} {dt : Slice decSymbol} (e : s.fse = some d) (h : d.actualTableLog.toNat ≤ 9)
    (f : firsts (s.fse.getD default) (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) dt) (g : began b c d.actualTableLog dt x.state) :
    begun s { fse := s.fse, state := x, «repeat» := s.«repeat» } b c := by
  have f : _ = List.take _ _ := f
  rw [one_shl _ h, Int.toNat_natCast, e] at f
  exact ⟨⟨dt, by rw [e]; exact f, by rw [e]; exact g⟩, rfl⟩
/-! `initialize`. -/
theorem holds_ll {d : fseDecoder} (h : goodLL d) : holds d := ⟨by have := h.size.1; simpa using this, h.size.2⟩
theorem holds_of {d : fseDecoder} (h : goodOF d) : holds d := ⟨by have := h.size.1; simpa using this, h.size.2⟩
theorem holds_ml {d : fseDecoder} (h : goodML d) : holds d := ⟨by have := h.size.1; simpa using this, h.size.2⟩
abbrev tb (o : Option fseDecoder) : List Nat := (o.getD default).dt.data.toList.map (·.toNat)
/-- What `sequenceDec.init` does, for a reader that is where it should be. -/
theorem begun_step {s t : sequenceDec} {b c : bitReader} (h : begun s t b c) (hs : holds (s.fse.getD default)) :
    reads c ∧ c.bitsRead.toNat ≤ b.bitsRead.toNat + 9 ∧ c.«in» = b.«in» ∧ (far b → far c) ∧ t = { s with state := t.state } ∧
      ∃ i, Zstd.Dec.Took (Zstd.Huff.stream (nb b.«in»)) (bs b) (bs c) (s.fse.getD default).actualTableLog.toNat i ∧ t.state.state.toNat = (tb s.fse).getD i 0 := by
  obtain ⟨⟨dt, q, e, o, a, u, v, i, hi, w, k⟩, e'⟩ := h
  have l := hs.2
  refine ⟨show Bits.Ok _ (nb c.«in») by rw [e]; exact o, by omega, e, fun f => ?_, e', i, ⟨v, hi, k⟩, ?_⟩
  · have f : _ ∨ _ := f
    show _ ∨ _
    rw [e]; omega
  · have z : 2 ^ (s.fse.getD default).actualTableLog.toNat ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) l
    have hd := hs.1
    have n : dt.data.size = 2 ^ (s.fse.getD default).actualTableLog.toNat := by
      have := congrArg List.length q; rw [List.length_take, Array.length_toList, Array.length_toList] at this; omega
    have hi' : i < dt.data.size := by omega
    have := congrArg (fun l => l[i]?) q
    simp only [List.getElem?_take_of_lt hi] at this
    rw [w]
    simp [hi', show i < (s.fse.getD default).dt.data.size by omega] at this ⊢
    rw [this]
theorem log_of {s : sequenceDec} {d : fseDecoder} (e : s.fse = some d) (h0 : ¬ s.fse = none) (h : ¬ s.fse = none → holds (s.fse.getD default)) : d.actualTableLog.toNat ≤ 9 := by
  have := (h h0).2; rwa [e] at this
theorem words_of' {s : sequenceDec} {d d' : fseDecoder} {dt : Slice decSymbol} (hs : (dt.data.size : Int) = (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0).toInt)
    (e : s.fse = some d) (e' : s.fse = some d') (h0 : ¬ s.fse = none) (h : ¬ s.fse = none → holds (s.fse.getD default)) : words dt d'.actualTableLog := by
  have := log_of e h0 h; cases e.symm.trans e'; exact words_of this hs
theorem begun_of' {s : sequenceDec} {x : fseState} {d d' : fseDecoder} {b c : bitReader} {dt : Slice decSymbol} (g : began b c d'.actualTableLog dt x.state)
    (f : firsts (s.fse.getD default) (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0) dt)
    (e : s.fse = some d) (e' : s.fse = some d') (h0 : ¬ s.fse = none) (h : ¬ s.fse = none → holds (s.fse.getD default)) : begun s { fse := s.fse, state := x, «repeat» := s.«repeat» } b c := by
  have := log_of e h0 h; cases e.symm.trans e'; exact begun_of e this f g
theorem begun_reads {s t : sequenceDec} {b c : bitReader} (h : begun s t b c) (h0 : s.fse ≠ none → holds (s.fse.getD default)) (h1 : ¬ t.fse = none) : reads c ∧ c.bitsRead.toNat ≤ b.bitsRead.toNat + 9 := by
  have e : t.fse = s.fse := by rw [h.2]
  have := begun_step h (h0 (e ▸ h1)); exact ⟨this.1, this.2.1⟩
theorem reads_ll {s t : sequenceDec} {b c : bitReader} (h : begun s t b c) (h0 : ¬ s.fse = none → goodLL (s.fse.getD default)) (h1 : ¬ t.fse = none) : reads c := (begun_reads h (fun q => holds_ll (h0 q)) h1).1
theorem reads_of {s t : sequenceDec} {b c : bitReader} (h : begun s t b c) (h0 : ¬ s.fse = none → goodOF (s.fse.getD default)) (h1 : ¬ t.fse = none) : reads c := (begun_reads h (fun q => holds_of (h0 q)) h1).1
theorem used_ll {s t : sequenceDec} {b c : bitReader} (h : begun s t b c) (h0 : ¬ s.fse = none → goodLL (s.fse.getD default)) (h1 : ¬ t.fse = none) (hb : (b.bitsRead.toNat : Int) ≤ 64) : (c.bitsRead.toNat : Int) ≤ 100 := by
  have := (begun_reads h (fun q => holds_ll (h0 q)) h1).2; omega
theorem used_of {s t s' t' : sequenceDec} {b c d : bitReader} (h' : begun s' t' c d) (h : begun s t b c) (h0 : ¬ s.fse = none → goodLL (s.fse.getD default)) (h1 : ¬ t.fse = none) (hb : (b.bitsRead.toNat : Int) ≤ 64)
    (h0' : ¬ s'.fse = none → goodOF (s'.fse.getD default)) (h1' : ¬ t'.fse = none) : (d.bitsRead.toNat : Int) ≤ 100 := by
  have := (begun_reads h (fun q => holds_ll (h0 q)) h1).2; have := (begun_reads h' (fun q => holds_of (h0' q)) h1').2; omega
theorem failed {e : Option Err} {P : Prop} (h : e.isSome = true) (f : ¬ e = none → P) : P := f fun q => by rw [q] at h; cases h
/-- `initialize` as a whole. -/
theorem initialized {v : sequenceDecs} {l o m : sequenceDec} {b b1 b2 b3 : bitReader} {br : Option bitReader} {fl fo fm : fseDecoder} {p : Slice Int64} {out : Slice UInt8} {w oc : Int64}
    (hb : reads b) (h64 : (b.bitsRead.toNat : Int) ≤ 64) (hf : far b) (el : l.fse = some fl) (eo : o.fse = some fo) (em : m.fse = some fm)
    (gl : ¬ v.litLengths.fse = none → goodLL (v.litLengths.fse.getD default)) (go : ¬ v.offsets.fse = none → goodOF (v.offsets.fse.getD default)) (gm : ¬ v.matchLengths.fse = none → goodML (v.matchLengths.fse.getD default))
    (h1 : begun v.litLengths l b b1) (h2 : begun v.offsets o b1 b2) (h3 : begun v.matchLengths m b2 b3) (hc : is b3 (br.getD default)) (hp : decgo.offsets p) :
    ∀ t : sequenceDecs, t = { v with litLengths := l, offsets := o, matchLengths := m, prevOffset := p, out := out, br := br, windowSize := w, maxBits := fl.maxBits + fo.maxBits + fm.maxBits, outCap := oc } →
    good t ∧ started b v t p w out oc := by
  intro t ht
  have a1 : l.fse = v.litLengths.fse := by rw [h1.2]
  have a2 : o.fse = v.offsets.fse := by rw [h2.2]
  have a3 : m.fse = v.matchLengths.fse := by rw [h3.2]
  rw [← a1, el] at gl; rw [← a2, eo] at go; rw [← a3, em] at gm
  have gl := gl (Option.some_ne_none _); have go := go (Option.some_ne_none _); have gm := gm (Option.some_ne_none _)
  simp only [Option.getD_some] at gl go gm
  obtain ⟨r1, u1, i1, f1, s1, l', k1, w1⟩ := begun_step h1 (by rw [← a1, el]; exact holds_ll gl)
  obtain ⟨r2, u2, i2, f2, s2, o', k2, w2⟩ := begun_step h2 (by rw [← a2, eo]; exact holds_of go)
  obtain ⟨r3, u3, i3, f3, s3, m', k3, w3⟩ := begun_step h3 (by rw [← a3, em]; exact holds_ml gm)
  have hc : br.getD default = b3 := hc
  rw [i1] at i2 k2; rw [i2] at i3 k3
  rw [← a1, el] at k1 w1; rw [← a2, eo] at k2 w2; rw [← a3, em] at k3 w3
  have far3 := f3 (f2 (f1 hf))
  have far3 : _ ∨ _ := far3
  obtain ⟨p0, p1, p2, p3⟩ := hp
  subst ht
  refine ⟨⟨?_, p0⟩, ?_, ?_, ?_⟩
  · refine Zstd.Dec.good_of (g := inp _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only; rw [hc]; exact r3.value
    · dsimp only; rw [hc, nb_len]; exact far3
    · dsimp only; rw [hc]; exact r3.used
    · dsimp only; rw [hc]; omega
    · intro q; cases q <;> dsimp only
      · rw [el]; exact gl
      · rw [em]; exact gm
      · rw [eo]; exact go
    · intro q; cases q <;> dsimp only
      · rw [el]; exact ⟨l', k1.index, w1⟩
      · rw [em]; exact ⟨m', k3.index, w3⟩
      · rw [eo]; exact ⟨o', k2.index, w2⟩
    · dsimp only; rw [el, eo, em]
      have := gl.most; have := go.most; have := gm.most
      simp only [reduceCtorEq, if_false, if_true] at *
      simp only [Option.getD_some, UInt8.toNat_add]; omega
    · dsimp only
      have n1 := nat_int (x := p.data[0]!) (by omega); have n2 := nat_int (x := p.data[1]!) (by omega); have n3 := nat_int (x := p.data[2]!) (by omega)
      have := (p.data[0]!).toInt_lt; have := (p.data[1]!).toInt_lt; have := (p.data[2]!).toInt_lt
      omega
  · refine Zstd.Dec.begun_of (g := inp _) (r0 := bs b) (r1 := bs b1) (r2 := bs b2) (r3 := bs b3) (l := l') (o := o') (m := m') (by dsimp only; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only; rw [hc, i3, el]; exact k1
    · dsimp only; rw [hc, i3, eo]; exact k2
    · dsimp only; rw [hc, i3, em]; exact k3
    · dsimp only; rw [hc]; exact ⟨rfl, rfl⟩
    · dsimp only; rw [el]; exact w1
    · dsimp only; rw [eo]; exact w2
    · dsimp only; rw [em]; exact w3
  · dsimp only; rw [hc]; exact i3
  · dsimp only; rw [← s1, ← s2, ← s3]
end decgo
