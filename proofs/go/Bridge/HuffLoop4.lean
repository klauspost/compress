import Bridge.HuffLoop
/-! Four streams in one input: the loops in assembly read them from the input, and Go from slices of it. -/
namespace Zstd.Huff

/-! A stream in the input. -/
theorem stream_lt {l : List Nat} (h : ∀ b ∈ l, b < 256) : stream l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [stream]
  | cons b t ih =>
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb); have := h b (List.mem_cons_self ..)
    rw [stream, List.length_cons, show 8 * (t.length + 1) = 8 + 8 * t.length by omega, Nat.pow_add]; omega
theorem stream_bit {l : List Nat} (h : ∀ b ∈ l, b < 256) (j : Nat) : (stream l).testBit j = (l.getD (j / 8) 0).testBit (j % 8) := by
  rw [← stream_byte h, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show j % 8 + 8 * (j / 8) = j by omega]
  simp [show j % 8 < 8 * 1 by omega]
theorem Within.get {src inn : List Nat} {s : Nat} (h : Within src inn s) {i : Nat} (hi : i < inn.length) : inn.getD i 0 = src.getD (s + i) 0 := by
  have e := h.2
  rw [e]; simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
theorem Within.lt {src inn : List Nat} {s : Nat} (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) : ∀ b ∈ inn, b < 256 := by
  intro b q; rw [h.2] at q; exact hb b (List.mem_of_mem_drop (List.mem_of_mem_take q))
theorem Within.bit {src inn : List Nat} {s : Nat} (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) {j : Nat} (hj : j < 8 * inn.length) :
    (stream inn).testBit j = (stream src).testBit (8 * s + j) := by
  rw [stream_bit (h.lt hb), stream_bit hb, h.get (by omega), show (8 * s + j) / 8 = s + j / 8 by omega, show (8 * s + j) % 8 = j % 8 by omega]

theorem peek_bit {N p L i : Nat} : (peek N p L).testBit i = (decide (i < L) && (decide (L ≤ i + p) && N.testBit (i + p - L))) := by
  rw [peek, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow]
/-- The two readings agree in the bits that the stream has. -/
theorem Within.peek {src inn : List Nat} {s : Nat} (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) {p L n : Nat} (hp : p ≤ 8 * inn.length) (h1 : n ≤ p) (h2 : n ≤ L) :
    peek (stream src) (8 * s + p) L / 2 ^ (L - n) = peek (stream inn) p L / 2 ^ (L - n) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, peek_bit, peek_bit]
  by_cases a : i + (L - n) < L
  · rw [h.bit hb (by omega), show 8 * s + (i + (L - n) + p - L) = i + (L - n) + (8 * s + p) - L by omega]
    simp [a, show L ≤ i + (L - n) + p by omega, show L ≤ i + (L - n) + (8 * s + p) by omega]
  · simp [a]

section
variable {T : Table} {src inn : List Nat} {s p : Nat}
/-- One symbol: if either reading finds one that the stream has all bits of, so does the other. -/
theorem entry_same (hT : T.Valid) (hP : T.Prefix) (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) (hp : p ≤ 8 * inn.length)
    (hn : T.entry (peek (stream src) (8 * s + p) T.L) % 256 ≤ p ∨ T.entry (peek (stream inn) p T.L) % 256 ≤ p) :
    T.entry (peek (stream src) (8 * s + p) T.L) = T.entry (peek (stream inn) p T.L) := by
  rcases hn with q | q
  · exact (hP _ _ peek_lt peek_lt (h.peek hb hp q (hT.bits _ peek_lt).2.1)).symm
  · exact hP _ _ peek_lt peek_lt (h.peek hb hp q (hT.bits _ peek_lt).2.1).symm
/-- The stream has all of its first `k` symbols: they are the same, and so is the place after them. -/
theorem run_same (hT : T.Valid) (hP : T.Prefix) (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) (hp : p ≤ 8 * inn.length) {k : Nat}
    (hn : ∀ i, i < k → T.entry (peek (stream inn) (pos T (stream inn) p i) T.L) % 256 ≤ pos T (stream inn) p i) :
    pos T (stream src) (8 * s + p) k = 8 * s + pos T (stream inn) p k ∧ ∀ i, i < k → sym T (stream src) (8 * s + p) i = sym T (stream inn) p i := by
  induction k with
  | zero => exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih fun i hi => hn i (by omega)
    have q := hn k (by omega)
    have e := entry_same hT hP h hb (Nat.le_trans (pos_mono (Nat.zero_le k)) hp) (.inr q)
    refine ⟨by rw [pos_succ, pos_succ, a, e]; omega, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact b i hi
    · rw [sym, sym, a, e]
/-- The same, if the assembly stayed above the start of the stream. -/
theorem run_above (hT : T.Valid) (hP : T.Prefix) (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) (hp : p ≤ 8 * inn.length) (hs : 0 < s) {k : Nat}
    (hk : 8 * s ≤ pos T (stream src) (8 * s + p) k) {i : Nat} (hi : i < k) : T.entry (peek (stream inn) (pos T (stream inn) p i) T.L) % 256 ≤ pos T (stream inn) p i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have a := (run_same hT hP h hb hp fun j hj => ih j hj (by omega)).1
    have m := pos_mono (T := T) (N := stream src) (p := 8 * s + p) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, pos_succ, a] at m
    have e := entry_same hT hP h hb (Nat.le_trans (pos_mono (Nat.zero_le i)) hp) (.inl (by omega : _ ≤ pos T (stream inn) p i))
    rw [← e]; omega

/-- A stream decodes to one thing, so to one length. -/
theorem Decodes.len {N : Nat} (hT : T.Valid) {a b : List Nat} (ha : Decodes T N p a) (hb : Decodes T N p b) : a.length = b.length := by
  have key : ∀ {a b : List Nat}, Decodes T N p a → Decodes T N p b → ¬ a.length < b.length := by
    intro a b ha hb q
    have := (hb.1 _ q).2; rw [ha.2] at this
    have := (hT.bits _ (peek_lt (N := N) (p := 0) (L := T.L))).1; omega
  have := key ha hb; have := key hb ha; omega

/-- What Go has of a stream after the assembly: the reader as it was left, whose bits below the start of the stream count as consumed. -/
theorem Going.back (hT : T.Valid) (hP : T.Prefix) (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) (hs : 0 < s) {k o c v left : Nat} {out : List Nat}
    (h0 : Huff.start inn ≤ 8 * inn.length) (hk : out.length = k) (ho : ∀ i, i < k → out.getD i 0 = sym T (stream src) (8 * s + Huff.start inn) i) (ok : Rd.Ok ⟨o, c, v⟩ inn)
    (e : 8 * s + Rd.at ⟨o, c, v⟩ = pos T (stream src) (8 * s + Huff.start inn) k) (l : left = Rd.at ⟨o, c, v⟩) : Going T inn inn ⟨o, c, v⟩ out left := by
  have a := fun i (hi : i < k) => run_above hT hP h hb h0 hs (k := k) (by omega) hi
  obtain ⟨b1, b2⟩ := run_same hT hP h hb h0 a
  exact .good rfl ok (by rw [hk]; omega) l fun i hi => by rw [hk] at hi; exact ⟨(ho i hi).trans (b2 i hi), a i hi⟩
/-- If the assembly came to the start of a stream or below it, the stream has no more than its `k` symbols. -/
theorem under (hT : T.Valid) (hP : T.Prefix) (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) (h0 : Huff.start inn ≤ 8 * inn.length) {k : Nat}
    (hk : pos T (stream src) (8 * s + Huff.start inn) k ≤ 8 * s) {all : List Nat} (d : Decodes T (stream inn) (Huff.start inn) all) : all.length ≤ k := by
  refine Nat.le_of_not_lt fun q => ?_
  have a := (run_same hT hP h hb h0 (k := k) fun i hi => (d.1 i (by omega)).2).1
  have := (d.1 k q).2; have := (hT.bits _ (peek_lt (N := stream inn) (p := pos T (stream inn) (Huff.start inn) k) (L := T.L))).1
  omega
end
theorem start_le {l : List Nat} (h : ∀ b ∈ l, b < 256) (h0 : l.getLastD 0 ≠ 0) : start l ≤ 8 * l.length ∧ 0 < l.length := by
  have hl : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl h0
    | cons => simp
  have : l.getLastD 0 < 256 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)]
    exact h _ (List.getElem_mem _)
  have := (Nat.log2_lt h0).2 (show _ < 2 ^ 8 from this)
  rw [start]; omega

/-! The jump table. -/
section
variable {src : List Nat}
theorem from4_mono {i j : Nat} (h : i ≤ j) : from4 src i ≤ from4 src j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)
theorem from4_pos {i : Nat} : 6 ≤ from4 src i := from4_mono (Nat.zero_le i)
theorem part_within (h : from4 src 3 < src.length) {i : Nat} (hi : i < 4) : Within src (part src i) (from4 src i) := by
  have a := from4_mono (src := src) (show i ≤ 3 by omega)
  have : (part src i).length = (if i < 3 then from4 src (i + 1) else src.length) - from4 src i := by
    rw [part, List.length_take, List.length_drop]
    split
    · have := from4_mono (src := src) (show i + 1 ≤ 3 by omega); omega
    · omega
  refine ⟨?_, by rw [this]; rfl⟩
  rw [this]; split
  · have := from4_mono (src := src) (show i + 1 ≤ 3 by omega); have := from4_mono (src := src) (show i ≤ i + 1 by omega); omega
  · omega
end

/-- Parts of two outputs are the same if their bytes are. -/
theorem piece_same {a b : List Nat} {p m : Nat} (hl : a.length = b.length) (h : ∀ x, p ≤ x → x < p + m → a.getD x 0 = b.getD x 0) : (a.drop p).take m = (b.drop p).take m := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, hl]
  · intro i h1 h2
    simp only [List.length_take, List.length_drop] at h1 h2
    have := h (p + i) (by omega) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p + i < a.length by omega), List.getElem?_eq_getElem (show p + i < b.length by omega), Option.getD_some] at this
    simpa using this
theorem piece_get {a : List Nat} {p m i : Nat} (h : i < m) : ((a.drop p).take m).getD i 0 = a.getD (p + i) 0 := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt h, List.getElem?_drop]
theorem piece_len {a : List Nat} {p m : Nat} : ((a.drop p).take m).length = min m (a.length - p) := by rw [List.length_take, List.length_drop]
theorem piece_snoc {a b : List Nat} {p m x : Nat} (hl : b.length = a.length) (hm : p + m < a.length) (h : ∀ y, b.getD y 0 = if y = p + m then x else a.getD y 0) :
    (b.drop p).take (m + 1) = (a.drop p).take m ++ [x] := by
  apply List.ext_getElem
  · rw [List.length_append, piece_len, piece_len, List.length_singleton]; omega
  · intro i h1 h2
    have h1' := h1
    rw [piece_len] at h1
    have e : ∀ (l : List Nat) (h : i < l.length), l[i] = l.getD i 0 := fun l h => by simp [List.getD_eq_getElem?_getD, h]
    rw [e _ h1', e _ h2, piece_get (by omega), h, getD_snoc, piece_len]
    by_cases q : i < m
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), piece_get q]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-! What `Decompress4X` keeps. `k` symbols of each stream come from the assembly. -/
variable (T : Table) (src : List Nat) (n : Nat)
/-- Nothing of `n` bytes is what the streams decode to. -/
def Nothing4 : Prop := ∀ out, out.length = n → ¬ Decodes4 T src out
/-- The streams are there, and none is empty. -/
def Split : Prop := from4 src 3 < src.length ∧ ∀ j, j < 4 → (part src j).getLastD 0 ≠ 0
/-- Stream `j` is at its symbol `k` in Go's form. -/
def Ready (inn : Nat → List Nat) (r : Nat → Rd) (dst : List Nat) (k j : Nat) : Prop :=
  Going T (part src j) (inn j) (r j) ((dst.drop (every dst.length * j)).take k) (r j).at
/-- Streams below `i` are in Go's form again, and the others are as the assembly left them. -/
structure Mid (inn : Nat → List Nat) (r : Nat → Rd) (dst : List Nat) (k i : Nat) : Prop where
  split : Split src
  room : k < every dst.length ∧ 3 * every dst.length + k < dst.length
  long : ∀ j, j < 4 → 8 ≤ (part src j).length
  parts : ∀ j, j < 4 → inn j = part src j
  out : ∀ j, j < 4 → ∀ x, x < k → dst.getD (every dst.length * j + x) 0 = sym T (stream src) (8 * from4 src j + start (part src j)) x
  ready : ∀ j, j < i → j < 4 → Ready T src inn r dst k j
  parked : ∀ j, i ≤ j → j < 4 → ∃ o c, o + 8 ≤ src.length ∧ c ≤ 7 ∧ 8 * o + 64 - c = pos T (stream src) (8 * from4 src j + start (part src j)) k ∧
    (r j).o = (o + 2 ^ 64 - from4 src j) % 2 ^ 64 ∧ (r j).v = scont (stream src) o c
/-- What `restoreFromAsm` makes of a reader that the assembly left at byte `o` of the input, with `c` bits consumed, if its stream starts at `s`: one in Go's form at the
same bit. -/
def Back (inn : List Nat) (r r' : Rd) : Prop :=
  ∀ N o c s, c ≤ 7 → o < 2 ^ 60 → s < 2 ^ 60 → r.o = (o + 2 ^ 64 - s) % 2 ^ 64 → r.v = scont N o c → r'.Ok inn ∧ 8 * s + r'.at = 8 * o + 64 - c
/-- When it returns an error: the reader is at the start of the stream or below it, or the window goes past the end. -/
def Gone (inn : List Nat) (r : Rd) : Prop :=
  ∀ N o c s, c ≤ 7 → o < 2 ^ 60 → s < 2 ^ 60 → r.o = (o + 2 ^ 64 - s) % 2 ^ 64 → r.v = scont N o c → 8 * o + 64 - c ≤ 8 * s ∨ inn.length < o - s + 8
/-- Streams below `i` are decoded, and the others are at their symbol `k`. -/
structure Outer (inn : Nat → List Nat) (r : Nat → Rd) (dst : List Nat) (k i : Nat) : Prop where
  split : Split src
  room : k ≤ every dst.length ∧ (0 < k → 3 * every dst.length + k ≤ dst.length)
  fit : ∀ j, j < i → every dst.length * j ≤ dst.length
  done : ∀ j, j < i → Decodes T (stream (part src j)) (start (part src j)) (slot dst j)
  ready : ∀ j, i ≤ j → j < 4 → Ready T src inn r dst k j
/-- How much stream `i` decodes to. -/
def share (i : Nat) : Nat := min (every n) (n - every n * i)
/-- Stream `i` is at its symbol `m`. -/
structure Inner (inn : Nat → List Nat) (r : Nat → Rd) (dst : List Nat) (k i m left : Nat) : Prop where
  split : Split src
  room : k ≤ every dst.length ∧ (0 < k → 3 * every dst.length + k ≤ dst.length)
  fit : ∀ j, j < i → every dst.length * j ≤ dst.length
  done : ∀ j, j < i → Decodes T (stream (part src j)) (start (part src j)) (slot dst j)
  ready : ∀ j, i < j → j < 4 → Ready T src inn r dst k j
  size : i < 4 ∧ k ≤ m ∧ m ≤ share dst.length i
  going : Going T (part src i) (inn i) (r i) ((dst.drop (every dst.length * i)).take m) left

variable {T src n} {inn inn' : Nat → List Nat} {r r' : Nat → Rd} {dst : List Nat} {k i m left : Nat}
theorem from4_part (h : Split src) (hb : ∀ b ∈ src, b < 256) (hi : i < 4) :
    Within src (part src i) (from4 src i) ∧ start (part src i) ≤ 8 * (part src i).length ∧ 0 < from4 src i := by
  have w := part_within h.1 hi
  exact ⟨w, (start_le (w.lt hb) (h.2 i hi)).1, Nat.lt_of_lt_of_le (by decide) from4_pos⟩
theorem mul_le {a : Nat} (h : i < 4) : a * i ≤ 3 * a := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega
theorem mul_lt {a j : Nat} (h : i < j) : a * i + a ≤ a * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a h
/-- The assembly did its part. -/
theorem Mid.start {r0 : Nat → Rd} {dst0 : List Nat} {limit : Nat} (hs : Split src) (hi : ∀ j, j < 4 → inn j = part src j) (hf : ∀ j, j < 4 → (r0 j).Full (inn j) ∧ (r0 j).at = Huff.start (part src j))
    (hr : limit < every dst0.length ∧ 3 * every dst0.length + limit < dst0.length) (l : Looped4 T src r0 r dst0 dst (every dst0.length) limit (from4 src) k) : Mid T src inn r dst k 0 := by
  have hl := l.size
  refine ⟨hs, by rw [hl.2]; omega, fun j hj => ?_, hi, fun j hj x hx => ?_, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj => ?_⟩
  · have := (hf j hj).1.window; rw [hi j hj] at this; omega
  · rw [hl.2, l.out j hj x hx, (hf j hj).2]
  · obtain ⟨o, c, a⟩ := l.readers j hj; rw [(hf j hj).2] at a; exact ⟨o, c, a⟩
/-- `restoreFromAsm` of the next reader. -/
theorem Mid.restore (hT : T.Valid) (hP : T.Prefix) (hb : ∀ b ∈ src, b < 256) (hn : src.length < 2 ^ 48) (h : Mid T src inn r dst k i) (hi : i < 4) :
    (Back (inn i) (r i) (r' i) → (∀ j, j ≠ i → r' j = r j) → Mid T src inn r' dst k (i + 1)) ∧ (Gone (inn i) (r i) → Nothing4 T src dst.length) := by
  obtain ⟨o, c, a1, a2, a3, a4, a5⟩ := h.parked i (Nat.le_refl i) hi
  obtain ⟨w, s1, s2⟩ := from4_part h.split hb hi
  have wl := w.1; have lo := h.long i hi
  have rm := h.room; have mi := mul_le (a := every dst.length) hi
  constructor
  · intro hr same; obtain ⟨y1, y2⟩ := hr _ o c _ a2 (by omega) (by omega) a4 a5
    rw [h.parts i hi] at y1
    refine ⟨h.split, h.room, h.long, h.parts, h.out, fun j hj h4 => ?_, fun j hj h4 => ?_⟩
    · by_cases e : j = i
      · subst e
        rw [Ready, h.parts j hi]
        exact Going.back hT hP w hb s2 s1 (by rw [piece_len]; omega) (fun x hx => (piece_get hx).trans (h.out j hi x hx)) y1 (y2.trans a3) rfl
      · have := h.ready j (by omega) h4; rwa [Ready, ← same j e] at this
    · rw [same j (by omega)]; exact h.parked j (by omega) h4
  · intro hr out hl d
    have z := hr _ o c _ a2 (by omega) (by omega) a4 a5
    rw [h.parts i hi] at z
    have ds := (d.streams i hi).2
    have sl : (slot out i).length = min (every dst.length) (dst.length - every dst.length * i) := by rw [slot, piece_len, hl]
    have p0 := pos_mono (T := T) (N := stream src) (p := 8 * from4 src i + Huff.start (part src i)) (Nat.zero_le k)
    have p0 : _ ≤ 8 * from4 src i + Huff.start (part src i) := p0
    have st : Huff.start (part src i) < 8 * (part src i).length := by
      have l0 := h.split.2 i hi
      have : (part src i).getLastD 0 < 256 := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : (part src i).length - 1 < (part src i).length)]
        exact w.lt hb _ (List.getElem_mem _)
      have := (Nat.log2_lt l0).2 (show _ < 2 ^ 8 from this)
      rw [Huff.start]; omega
    rcases z with z | z
    · have := under hT hP w hb s1 (k := k) (by omega) ds; omega
    · omega
theorem Mid.done (h : Mid T src inn r dst k 4) : Outer T src inn r dst k 0 :=
  ⟨h.split, by have := h.room; omega, fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj => h.ready j hj hj⟩
/-- Without the assembly. -/
theorem Outer.start (h : Split src) (hr : ∀ j, j < 4 → inn j = part src j ∧ (r j).Ok (inn j) ∧ (r j).at = Huff.start (part src j)) : Outer T src inn r dst 0 0 := by
  refine ⟨h, by omega, fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj => ?_⟩
  obtain ⟨a, b, c⟩ := hr j hj
  rw [Ready, List.take_zero, a]; rw [a] at b
  exact Going.start b c rfl
theorem Outer.enter (h : Outer T src inn r dst k i) (hi : i < 4) : Inner T src inn r dst k i k (r i).at := by
  have rm := h.room; have := mul_le (a := every dst.length) hi
  exact ⟨h.split, h.room, h.fit, h.done, fun j hj => h.ready j (by omega), ⟨hi, Nat.le_refl k, by rw [share]; omega⟩, h.ready i (Nat.le_refl i) hi⟩
theorem Outer.whole (h : Outer T src inn r dst k 4) : Decodes4 T src dst :=
  ⟨⟨h.split.1, by have := h.fit 3 (by decide); omega⟩, fun j hj => ⟨h.split.2 j hj, h.done j hj⟩⟩

theorem Inner.len (h : Inner T src inn r dst k i m left) : ((dst.drop (every dst.length * i)).take m).length = m := by
  have := h.size.2.2; rw [share] at this; rw [piece_len]; omega
/-- The reader changes, and the place does not. -/
theorem Inner.reader (h : Inner T src inn r dst k i m left) (same : ∀ j, j ≠ i → inn' j = inn j ∧ r' j = r j)
    (g : Going T (part src i) (inn' i) (r' i) ((dst.drop (every dst.length * i)).take m) left) : Inner T src inn' r' dst k i m left :=
  ⟨h.split, h.room, h.fit, h.done, fun j hj h4 => by obtain ⟨a, b⟩ := same j (by omega); rw [Ready, a, b]; exact h.ready j hj h4, h.size, g⟩
/-- One symbol more. -/
theorem Inner.push {dst' : List Nat} {x left' : Nat} (h : Inner T src inn r dst k i m left) (hm : m < share dst.length i) (same : ∀ j, j ≠ i → inn' j = inn j ∧ r' j = r j) (hl : dst'.length = dst.length)
    (hx : ∀ y, dst'.getD y 0 = if y = every dst.length * i + m then x else dst.getD y 0)
    (g : Going T (part src i) (inn' i) (r' i) ((dst.drop (every dst.length * i)).take m ++ [x]) left') : Inner T src inn' r' dst' k i (m + 1) left' := by
  have hm' := hm; rw [share] at hm'
  refine ⟨h.split, by rw [hl]; exact h.room, by rw [hl]; exact h.fit, fun j hj => ?_, fun j hj h4 => ?_, by have := h.size; rw [hl]; omega, ?_⟩
  · have := mul_lt (a := every dst.length) hj
    rw [slot, hl, piece_same hl fun y _ _ => by rw [hx, ite_eq_right (by omega)]]; exact h.done j hj
  · have := mul_lt (a := every dst.length) hj; have := h.room.1
    obtain ⟨a, b⟩ := same j (by omega)
    rw [Ready, hl, a, b, piece_same hl fun y _ _ => by rw [hx, ite_eq_right (by omega)]]; exact h.ready j hj h4
  · rw [hl, piece_snoc hl (by omega) hx]; exact g
theorem Inner.full (h : Inner T src inn r dst k i m left) (h0 : 0 < left) (hm : share dst.length i ≤ m) : Nothing4 T src dst.length := by
  intro out hl d
  have := h.going.full h0 (d.streams i h.size.1).2
  rw [h.len, slot, piece_len, hl] at this; rw [share] at hm; omega
theorem Inner.short (hT : T.Valid) (h : Inner T src inn r dst k i m 0) (hd : dst.length < 2 ^ 48) (hm : m ≠ share dst.length i ∨ dst.length < every dst.length * i) : Nothing4 T src dst.length := by
  intro out hl d
  have hs := h.size
  have a := (h.going.done (by rw [h.len]; rw [share] at hs; omega)).1.len hT (d.streams i hs.1).2
  rw [h.len, slot, piece_len, hl] at a
  have := d.sizes.2; rw [hl] at this
  have := mul_le (a := every dst.length) hs.1
  rcases hm with hm | hm
  · exact hm (by rw [share]; exact a)
  · omega
theorem Inner.leave (h : Inner T src inn r dst k i m 0) (hd : dst.length < 2 ^ 48) (hm : m = share dst.length i) (hf : every dst.length * i ≤ dst.length) (same : ∀ j, j ≠ i → inn' j = inn j ∧ r' j = r j) :
    Outer T src inn' r' dst k (i + 1) := by
  have a := (h.going.done (by rw [h.len]; have := h.size; rw [share] at this; omega)).1
  refine ⟨h.split, h.room, fun j hj => ?_, fun j hj => ?_, fun j hj h4 => ?_⟩
  · by_cases e : j = i
    · rw [e]; exact hf
    · exact h.fit j (by omega)
  · by_cases e : j = i
    · subst e
      have : slot dst j = (dst.drop (every dst.length * j)).take m := by
        rw [slot, hm, share, ← List.length_drop, List.take_eq_take_iff]; omega
      rw [this]; exact a
    · exact h.done j (by omega)
  · obtain ⟨p, q⟩ := same j (by omega); rw [Ready, p, q]; exact h.ready j (by omega) h4
end Zstd.Huff
