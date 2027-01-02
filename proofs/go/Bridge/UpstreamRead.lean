import Bridge.UpstreamDecode
/-! Upstream reads the descriptions of tables that we say are there, and no others. -/
namespace Zstd.Upstream
open Zstd.Bits Zstd.Input
open Zstd.Fse (Valid cells)

variable {b : ByteArray} {k : StreamKind}
local notation "N" => Huff.stream (nums b)

theorem readBits_back {p n : Nat} {x : Nat × ForwardBits} (h : (⟨b, p, k⟩ : ForwardBits).readBits n = .ok x) : p + n ≤ 8 * b.size ∧ x = (N / 2 ^ p % 2 ^ n, ⟨b, p + n, k⟩) := by
  by_cases c : p + n ≤ 8 * b.size
  · rw [readBits_eq c] at h; cases h; exact ⟨c, rfl⟩
  · have : (⟨b, p, k⟩ : ForwardBits).bitPos + n > (⟨b, p, k⟩ : ForwardBits).totalBits := by simp only [ForwardBits.totalBits]; omega
    unfold ForwardBits.readBits at h; rw [ite_eq_left this] at h; cases h

theorem prob_back {p most : Nat} (h1 : 1 < most) {y : Int × ForwardBits} (h : Fse.readProbability ⟨b, p, k⟩ (most - 1) = .ok y) :
    p + size most (N / 2 ^ p % 2 ^ width most) ≤ 8 * b.size ∧ y = ((val most (N / 2 ^ p % 2 ^ width most) : Int) - 1, ⟨b, p + size most (N / 2 ^ p % 2 ^ width most), k⟩) := by
  suffices s : p + size most (N / 2 ^ p % 2 ^ width most) ≤ 8 * b.size by
    rw [prob_eq h1 _ rfl s] at h; cases h; exact ⟨s, rfl⟩
  obtain ⟨w1, w2, w3⟩ := width_of (show 1 ≤ most by omega)
  have w0 : 1 ≤ width most := by unfold width; omega
  have m1 : most - 1 + 1 = most := by omega
  have lo : N / 2 ^ p % 2 ^ (width most - 1) = N / 2 ^ p % 2 ^ width most % 2 ^ (width most - 1) := by rw [w3, Nat.mod_mul_left_mod]
  unfold Fse.readProbability at h
  simp only [m1, Fse.highestBit, show most.log2 + 1 = width most from rfl, Nat.one_shiftLeft] at h
  obtain ⟨x, e1, h⟩ := bind_back h
  obtain ⟨l1, rfl⟩ := readBits_back e1
  simp only at h
  rw [show 2 ^ width most - 1 - most = short most from rfl, lo] at h
  by_cases c : N / 2 ^ p % 2 ^ width most % 2 ^ (width most - 1) < short most
  · unfold size; rw [ite_eq_left c]; exact l1
  · rw [ite_eq_right c] at h
    obtain ⟨x, e2, h⟩ := bind_back h
    have := (readBits_back e2).1
    unfold size; rw [ite_eq_right c]; omega

variable {L p0 most : Nat}
theorem zeros_back : ∀ (n i p y : Nat) (f : List Int) (s : Run), Follows N (8 * b.size) L p0 f most p true → y = f.length → forIn (List.range' i n) ((⟨b, p, k⟩ : ForwardBits), y, f, 3) zero = .ok s → s.2.2.2 ≠ 3 →
    ∃ p', p ≤ p' ∧ p' ≤ 8 * b.size ∧ s.1 = ⟨b, p', k⟩ ∧ s.2.1 = s.2.2.1.length ∧ Follows N (8 * b.size) L p0 s.2.2.1 most p' false
  | 0, i, p, y, f, s, _, _, e, h3 => by cases e; exact absurd rfl h3
  | n + 1, i, p, y, f, s, F, hy, e, h3 => by
    rw [List.range'_succ, List.forIn_cons] at e
    obtain ⟨t, e1, e⟩ := bind_back e
    unfold zero at e1; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at e1
    obtain ⟨x, e2, e1⟩ := bind_back e1
    obtain ⟨l, rfl⟩ := readBits_back e2
    obtain ⟨u, e3, e1⟩ := bind_back e1
    simp only at e3
    rw [fill] at e3; cases e3; cases e1
    simp only at e
    have w4 : N / 2 ^ p % 2 ^ 2 = N / 2 ^ p % 4 := rfl
    by_cases c : N / 2 ^ p % 4 = 3
    · rw [w4, c] at e
      obtain ⟨p', h1, h2, h⟩ := zeros_back n (i + 1) (p + 2) _ _ s (F.three (w := N / 2 ^ p) (fun _ => rfl) c) (by simp [hy]) e h3
      exact ⟨p', by omega, h2, h⟩
    · rw [zero_last (by rw [w4]; exact c)] at e; cases e
      exact ⟨p + 2, by omega, l, rfl, by simp [hy], F.last (w := N / 2 ^ p) (fun _ => rfl) c⟩

/-- Between two turns: the input has a table exactly if it has the rest of one behind what is read. -/
def Far (b : ByteArray) (k : StreamKind) (m L p0 : Nat) (_ : Nat) (s : Reading) : Prop := ∃ (p most : Nat), 1 ≤ most ∧ p0 ≤ p ∧ p ≤ 8 * b.size ∧ s.1 = ⟨b, p, k⟩ ∧ s.2.1 = (most : Int) - 1 ∧ s.2.2.1 = s.2.2.2.length ∧
  Follows (Huff.stream (nums b)) (8 * b.size) L p0 s.2.2.2 most p false ∧ (most = 1 → s.2.2.2.length ≤ m + 1)

theorem turn_back {m i j : Nat} {s : Reading} {t : ForInStep Reading} (h : Far b k m L p0 j s) (e : turn m i s = .ok t) : ∃ s', t = .yield s' ∧ Far b k m L p0 (j + 1) s' := by
  obtain ⟨p, most, h1, h0, h2, h3, h4, h5, F, h6⟩ := h
  obtain ⟨r, rem, y, f⟩ := s
  simp only at h3 h4 h5 F h6; subst h3 h4 h5
  unfold turn at e
  by_cases c1 : most = 1
  · subst c1
    simp only at e; rw [ite_eq_right (by omega)] at e; cases e
    exact ⟨_, rfl, p, 1, h1, h0, h2, rfl, rfl, rfl, F, h6⟩
  have c1 : 1 < most := by omega
  simp only at e; rw [ite_eq_left (by omega)] at e
  split at e
  · cases e
  rename_i few
  have tn : ((most : Int) - 1).toNat = most - 1 := by omega
  unfold count at e; simp only [tn] at e
  obtain ⟨x, e1, e⟩ := bind_back e
  obtain ⟨l, rfl⟩ := prob_back c1 e1
  have F' := F.number (w := N / 2 ^ p) c1 (fun _ _ _ => rfl) rfl
  have vl := val_le (most := most) (x := N / 2 ^ p % 2 ^ width most) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))
  generalize val most (N / 2 ^ p % 2 ^ width most) = v at *
  generalize size most (N / 2 ^ p % 2 ^ width most) = z at *
  simp only at e
  by_cases v1 : v = 1
  · subst v1
    rw [ite_eq_left (by simp)] at e
    obtain ⟨s, e2, e⟩ := bind_back e
    split at e
    · cases e
    rename_i q
    cases e
    have c0 : most - cells (((1 : Nat) : Int) - 1) = most := by simp [cells]
    rw [c0] at F'
    obtain ⟨p', g1, g2, g3, g4, g5⟩ := zeros_back _ _ _ _ _ s (by simpa using F') (by simp) e2 (by simpa using q)
    exact ⟨_, rfl, p', most, h1, by omega, g2, g3, by simp only; omega, g4, g5, fun h => by omega⟩
  · rw [ite_eq_right (by simp; omega)] at e
    cases e
    refine ⟨_, rfl, p + z, most - cells ((v : Int) - 1), ?_, by omega, l, rfl, ?_, by simp, ?_, fun _ => by simp only [List.length_append, List.length_singleton]; omega⟩
    · unfold cells; split <;> omega
    · simp only; unfold cells; split <;> omega
    · simpa [v1] using F'

/-- What upstream has read, if it has no error. No other reading is right. -/
theorem describe_back {top m : Nat} {t : Fse.Table} {r : ForwardBits} (ht : top ≤ 9) (e : Fse.decodeTable ⟨b, 0, k⟩ top m = .ok (t, r)) : ∃ L c, Probabilities (nums b) L c r.bytesConsumed ∧ L ≤ top ∧ c.length ≤ m + 1 ∧ Fse.buildTable c L = .ok t ∧
    ∀ L' c' used', Probabilities (nums b) L' c' used' → L' = L ∧ c' = c ∧ used' = r.bytesConsumed := by
  unfold Fse.decodeTable at e
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  obtain ⟨x, e1, e⟩ := bind_back e
  obtain ⟨l4, rfl⟩ := readBits_back e1
  simp only at e
  split at e
  · cases e
  rename_i hL
  obtain ⟨s, e2, e⟩ := bind_back e
  generalize hl : N / 2 ^ 0 % 2 ^ 4 + 5 = L at *
  obtain ⟨p, most, g1, g0, g2, g3, g4, g5, F, g6⟩ := forIn_back (f := turn m) (Far b k m L 4) _ 0 _ _ (fun j _ s t hs ht => turn_back hs ht)
    ⟨4, 2 ^ L + 1, Nat.le_add_left .., Nat.le_refl _, by omega, rfl, by simp only; rw [Int.natCast_add, Int.natCast_pow]; exact (Int.add_sub_cancel ..).symm, rfl, .start, fun _ => by simp⟩ e2
  split at e
  · cases e
  rename_i q
  obtain ⟨t', e3, e⟩ := bind_back e
  cases e
  obtain rfl : most = 1 := by omega
  have lo : N / 2 ^ (8 * 0) % 16 = L - 5 := by rw [← hl]; simp
  have pi := fun L c used => probabilities_iff (L := L) (c := c) (used := used) (k := 0) (nums_lt b) (Nat.zero_le _)
  have eu : s.1.bytesConsumed = (p - 8 * 0 + 7) / 8 := by rw [g3]; simp [ForwardBits.bytesConsumed]
  refine ⟨L, _, (pi _ _ _).2 ⟨by omega, lo, p, (F.done g2).2 ⟨rfl, rfl⟩, by rw [nums_length]; exact g2, eu⟩, by omega, g6 rfl, e3, fun L' c' used' h => ?_⟩
  obtain ⟨a1, a2, e, a3, a4, rfl⟩ := (pi _ _ _).1 h
  obtain rfl : L' = L := by omega
  rw [nums_length] at a4
  obtain ⟨rfl, rfl⟩ := (F.done a4).1 a3
  exact ⟨rfl, rfl, eu.symm⟩

theorem describes : Describes := fun k bs top most used t ht => by
  constructor
  · rintro ⟨r, e, rfl⟩
    obtain ⟨L, c, h1, h2, h3, h4, -⟩ := describe_back ht e
    exact ⟨L, c, h1, h2, h3, h4⟩
  · rintro ⟨L, c, h1, h2, h3, h4⟩
    obtain ⟨-, rfl⟩ := (Builds.fse h1.valid h4).kept
    have two : 2 ≤ (c.filter (· ≠ 0)).length := Nat.le_of_not_lt fun few => by rw [few_codes h1.valid few] at h4; cases h4
    obtain ⟨r, r1, r2, -⟩ := describe (k := k) h1 h2 h3 two
    exact ⟨r, r1, r2⟩
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Input
open Zstd.Fse (Valid Cell cell cells)

private theorem then_error {α β : Type} {x : DecodeResult α} {g : α → DecodeResult β} {e} (h : x = .error e) : (x >>= g) = .error e := by rw [h]; rfl

/-- Two weights in each turn, for a loop `f` that takes them like that: it gets what `turns` says, or it has an error. -/
theorem weights_turns {L : Nat} {c : List Int} {f : Nat → Pass → DecodeResult (ForInStep Pass)} (v : Valid L c)
    (e1 : ∀ i a b (r : BackwardBits) out e1 e2, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → 254 ≤ out.length → ∃ e, f i (none, a, b, r, out) = .error e)
    (e2 : ∀ i a b (r : BackwardBits) out e1 e2, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → e1.numBits ≤ r.remaining → r.remaining - e1.numBits < e2.numBits → out.length = 253 → ∃ e, f i (none, a, b, r, out) = .error e)
    (h1 : ∀ i a b (r : BackwardBits) out e1 e2, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → r.remaining < e1.numBits → out.length + 2 ≤ 255 →
      ∃ s, f i (none, a, b, r, out) = .ok (.done (some (out ++ [e1.symbol.toUInt8] ++ [e2.symbol.toUInt8]), s)))
    (h2 : ∀ i a b (r : BackwardBits) out e1 e2 e3, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → (table L c).entry (e1.baseline + r.peekValue e1.numBits) = .ok e3 →
      e1.numBits ≤ r.remaining → r.remaining - e1.numBits < e2.numBits → out.length + 3 ≤ 255 →
      ∃ s, f i (none, a, b, r, out) = .ok (.done (some (out ++ [e1.symbol.toUInt8] ++ [e2.symbol.toUInt8] ++ [e3.symbol.toUInt8]), s)))
    (h3 : ∀ i a b (r : BackwardBits) out e1 e2, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → e1.numBits ≤ r.remaining → e2.numBits ≤ r.remaining - e1.numBits → out.length + 2 ≤ 255 →
      f i (none, a, b, r, out) = .ok (.yield (none, e1.baseline + r.peekValue e1.numBits, e2.baseline + (r.consume e1.numBits).peekValue e2.numBits, (r.consume e1.numBits).consume e2.numBits,
        out ++ [e1.symbol.toUInt8] ++ [e2.symbol.toUInt8]))) :
    ∀ (m i a b : Nat) (r : BackwardBits) (out : List UInt8), a < 2 ^ L → b < 2 ^ L → 255 - out.length < 2 * m →
      match turns (cell L c) a b (below (Huff.stream (nums r.bytes)) r.remaining) (255 - out.length) with
      | some ws => ∃ s, forIn (List.range' i m) ((none, a, b, r, out) : Pass) f = .ok (some (out ++ ws.map (·.toUInt8)), s)
      | none => ∃ e, forIn (List.range' i m) ((none, a, b, r, out) : Pass) f = .error e
  | 0, _, _, _, _, _, _, _, h => by omega
  | m + 1, i, a, b, r, out, ha, hb, hm => by
    have ea := entry_eq (c := c) ha
    have eb := entry_eq (c := c) hb
    rw [List.range'_succ, List.forIn_cons]
    by_cases full : 254 ≤ out.length
    · obtain ⟨e, he⟩ := e1 i a b r out _ _ ea eb full
      have : turns (cell L c) a b (below (Huff.stream (nums r.bytes)) r.remaining) (255 - out.length) = none := by
        obtain h | h : 255 - out.length = 0 ∨ 255 - out.length = 1 := by omega
        all_goals rw [h]; rfl
      rw [this]; exact ⟨e, then_error he⟩
    obtain ⟨room, hr⟩ : ∃ room, 255 - out.length = room + 2 := ⟨253 - out.length, by omega⟩
    rw [hr]; simp only [turns, below_length]
    by_cases p : r.remaining < (cell L c a).bits
    · rw [ite_eq_left p]
      obtain ⟨s, hs⟩ := h1 i a b r out _ _ ea eb p (by omega)
      exact ⟨s, (then_ok hs).trans (by simp [pure, Except.pure])⟩
    rw [ite_eq_right p, ← peek_value, below_drop]
    have hx : (cell L c a).base + r.peekValue (cell L c a).bits < 2 ^ L := by rw [peek_value]; exact next_lt v ha _
    have ex := entry_eq (c := c) hx
    by_cases q : r.remaining - (cell L c a).bits < (cell L c b).bits
    · cases room with
      | zero =>
        obtain ⟨e, he⟩ := e2 i a b r out _ _ ea eb (by simp only; omega) q (by omega)
        have : turns (cell L c) b ((cell L c a).base + r.peekValue (cell L c a).bits) (below (Huff.stream (nums r.bytes)) (r.remaining - (cell L c a).bits)) (0 + 1) = none := rfl
        rw [this]; exact ⟨e, then_error he⟩
      | succ room =>
        simp only [turns, below_length]; rw [ite_eq_left q]
        obtain ⟨s, hs⟩ := h2 i a b r out _ _ _ ea eb ex (by simp only; omega) q (by omega)
        exact ⟨s, (then_ok hs).trans (by simp [pure, Except.pure])⟩
    have hs := h3 i a b r out _ _ ea eb (by simp only; omega) (by simp only; omega) (by omega)
    have pk : (cell L c b).base + value (cell L c b).bits (below (Huff.stream (nums r.bytes)) (r.remaining - (cell L c a).bits)) = (cell L c b).base + (r.consume (cell L c a).bits).peekValue (cell L c b).bits := by rw [peek_value]; rfl
    have IH := weights_turns v e1 e2 h1 h2 h3 m (i + 1) ((cell L c a).base + r.peekValue (cell L c a).bits) ((cell L c b).base + (r.consume (cell L c a).bits).peekValue (cell L c b).bits) ((r.consume (cell L c a).bits).consume (cell L c b).bits)
      (out ++ [(cell L c a).sym.toUInt8] ++ [(cell L c b).sym.toUInt8]) hx (by rw [← pk]; exact next_lt v hb _) (by simp; omega)
    have lr : 255 - (out ++ [(cell L c a).sym.toUInt8] ++ [(cell L c b).sym.toUInt8]).length = room := by simp; omega
    rw [lr] at IH
    have st : ((r.consume (cell L c a).bits).consume (cell L c b).bits).remaining = r.remaining - (cell L c a).bits - (cell L c b).bits := rfl
    rw [st, show ((r.consume (cell L c a).bits).consume (cell L c b).bits).bytes = r.bytes from rfl] at IH
    simp only [hs, bind, Except.bind]
    cases room with
    | zero => exact IH
    | succ room =>
      simp only [turns, below_length]; rw [ite_eq_right q, below_drop, pk]
      revert IH
      cases turns (cell L c) _ _ _ (room + 1) with
      | none => exact id
      | some ws => rintro ⟨s, h⟩; exact ⟨s, h.trans (by simp)⟩

/-- **Upstream gets the weights that we say are there**, or an error. -/
theorem weights_eq {L : Nat} {c : List Int} (v : Valid L c) (r : BackwardBits) :
    match (if 2 * L ≤ r.remaining then let bs := below (Huff.stream (nums r.bytes)) r.remaining; turns (cell L c) (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) 255 else none) with
    | some ws => (table L c).decodeInterleaved2 r 255 = .ok (ws.map (·.toUInt8))
    | none => ∃ e, (table L c).decodeInterleaved2 r 255 = .error e := by
  have rd : ∀ (r : BackwardBits), (table L c).initState r = if r.remaining < L then .error (.streamTruncated r.stream) else .ok (value L (below (Huff.stream (nums r.bytes)) r.remaining), r.consume L) := fun r => by
    show r.readValue L = _
    unfold BackwardBits.readValue; split
    · rfl
    · rw [peek_value]; rfl
  unfold Fse.Table.decodeInterleaved2
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  by_cases h1 : r.remaining < L
  · rw [ite_eq_right (by omega)]; exact ⟨_, by rw [rd, ite_eq_left h1]; rfl⟩
  have r1 := rd r; rw [ite_eq_right h1] at r1
  have r2 := rd (r.consume L)
  rw [show (r.consume L).remaining = r.remaining - L from rfl, show (r.consume L).bytes = r.bytes from rfl] at r2
  by_cases h2 : r.remaining - L < L
  · rw [ite_eq_right (by omega)]; rw [ite_eq_left h2] at r2
    exact ⟨_, (then_ok r1).trans (then_error r2)⟩
  rw [ite_eq_right h2] at r2
  rw [ite_eq_left (by omega)]
  have sz : [:255 + 2].size = 257 := by simp [Std.Legacy.Range.size]
  rw [sz]
  have lp := weights_turns (f := ?f) v ?_ ?_ ?_ ?_ ?_ 257 0 (value L (below (Huff.stream (nums r.bytes)) r.remaining)) (value L (below (Huff.stream (nums r.bytes)) (r.remaining - L))) ((r.consume L).consume L) [] value_lt value_lt (by simp)
  · simp only [below_drop]
    have st : ((r.consume L).consume L).remaining = r.remaining - 2 * L := by simp only [BackwardBits.consume]; omega
    rw [st, show ((r.consume L).consume L).bytes = r.bytes from rfl] at lp
    simp only [List.length_nil, Nat.sub_zero] at lp
    revert lp
    cases turns (cell L c) _ _ _ 255 with
    | none => rintro ⟨e, h⟩; refine ⟨e, (then_ok r1).trans ((then_ok r2).trans ?_)⟩; exact (congrArg (· >>= _) h).trans rfl
    | some ws => rintro ⟨s, h⟩; exact (then_ok r1).trans ((then_ok r2).trans ((then_ok h).trans rfl))
  · intro i a b r out e1 e2 g1 g2 g3
    simp only [g1, g2, BackwardBits.readValuePad, List.length_append, List.length_singleton]
    by_cases c1 : 255 ≤ out.length
    · rw [ite_eq_left (by omega)]; exact ⟨_, rfl⟩
    rw [ite_eq_right (by omega)]
    simp only [bind, Except.bind, pure, Except.pure]
    split <;> (rw [ite_eq_left (by omega : out.length + 1 ≥ 255)]; exact ⟨_, rfl⟩)
  · intro i a b r out e1 e2 g1 g2 g3 g4 g5
    simp only [g1, g2, BackwardBits.readValuePad, List.length_append, List.length_singleton]
    rw [ite_eq_right (by omega)]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by simp only [BackwardBits.consume]; omega), ite_eq_left (by omega)]
    exact ⟨_, rfl⟩
  · intro i a b r out e1 e2 g1 g2 g3 g4
    refine ⟨(a, b, r.consume e1.numBits, out ++ [e1.symbol.toUInt8]), ?_⟩
    simp only [g1, g2, BackwardBits.readValuePad, List.length_append, List.length_singleton]
    rw [ite_eq_right (by omega)]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_left g3, ite_eq_right (by omega)]
  · intro i a b r out e1 e2 e3 g1 g2 g3 g4 g5 g6
    refine ⟨(a, b, (r.consume e1.numBits).consume e2.numBits, out ++ [e1.symbol.toUInt8] ++ [e2.symbol.toUInt8]), ?_⟩
    simp only [g1, g2, BackwardBits.readValuePad, List.length_append, List.length_singleton]
    rw [ite_eq_right (by omega)]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by simp only [BackwardBits.consume]; omega), ite_eq_right (by omega)]
    simp only [g3]
  · intro i a b r out e1 e2 g1 g2 g3 g4 g5
    simp only [g1, g2, BackwardBits.readValuePad, List.length_append, List.length_singleton]
    rw [ite_eq_right (by omega)]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp only [BackwardBits.consume]; omega)]
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Input
open Zstd.Fse (Valid Cell cell cells)
open Zstd.Huff (Codes Whole cnt acc halves)

theorem sums_back : ∀ (l : List Nat) (k s : Nat), forIn (m := DecodeResult) l k (fun w s => if w > 11 + 1 then do
        throw DecodeError.weightTooLarge
        if (w != 0) = true then pure (.yield (s + 2 ^ (w - 1))) else pure (.yield s)
      else if (w != 0) = true then pure (.yield (s + 2 ^ (w - 1))) else pure (.yield s)) = .ok s → ∀ w ∈ l, w ≤ 12
  | [], _, _, _, _, h => by cases h
  | x :: l, k, s, e, w, h => by
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e⟩ := bind_back e
    split at e1
    · cases e1
    rename_i hx
    rcases List.mem_cons.1 h with rfl | h
    · omega
    split at e1 <;> cases e1 <;> exact sums_back l _ s e w h
theorem most_back : ∀ (l : List (Nat × Nat)) (k s : Nat), forIn (m := DecodeResult) l k (fun x s => pure (.yield (max s x.2))) = .ok s → k ≤ s ∧ ∀ x ∈ l, x.2 ≤ s
  | [], k, s, e => by cases e; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: l, k, s, e => by
    rw [List.forIn_cons] at e
    obtain ⟨a, b⟩ := most_back l (max k x.2) s e
    exact ⟨by omega, fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; · omega
                                    · exact b y hy⟩

theorem else_back {α : Type} {p : Prop} [Decidable p] {a b : DecodeResult α} {x : α} (e : (if p then a else b) = .ok x) (h : a = .ok x → False) : ¬ p ∧ b = .ok x := by
  by_cases q : p
  · rw [ite_eq_left q] at e; exact (h e).elim
  · rw [ite_eq_right q] at e; exact ⟨q, e⟩

/-- If upstream makes a table of the weights, they are those of a table. -/
theorem built_back {wd : List Nat} {t : Huffman.Table} (e : Huffman.buildFromWeights wd 11 = .ok t) : ∃ x, Codes (wd ++ [x]) := by
  unfold Huffman.buildFromWeights at e
  obtain ⟨T, e1, e⟩ := bind_back e
  have lo := sums_back _ _ _ e1
  obtain ⟨T', t1, t2⟩ := sums wd 0 lo
  obtain rfl : T' = T := Except.ok.inj (t1.symm.trans e1)
  rw [Nat.zero_add] at t2
  obtain ⟨h0, e⟩ := else_back e fun h => by cases h
  obtain ⟨h1, e⟩ := else_back e fun h => by cases h
  obtain ⟨_, e⟩ := else_back e fun h => by cases h
  obtain ⟨h3, e⟩ := else_back e fun h => by cases h
  obtain ⟨M, e2, e⟩ := bind_back e
  have h4 := (else_back e fun h => by cases h).1
  clear e
  have h0 : T' ≠ 0 := by simpa using h0
  generalize hL : Fse.highestBit T' + 1 = L at h1 h3 e2
  generalize hx : Fse.highestBit (2 ^ L - T') + 1 = x at h3 e2
  have hL : T'.log2 + 1 = L := hL
  have hx : (2 ^ L - T').log2 + 1 = x := hx
  obtain ⟨l1, l2⟩ := (Nat.log2_eq_iff h0).1 rfl
  rw [hL] at l2
  have one : 1 ∈ wd ++ [x] := by simp at h3 ⊢; exact Classical.or_iff_not_imp_left.2 h3
  have mx := (most_back (lengths L (wd ++ [x])) 0 M e2).2
  have h11 : L ≤ 11 := by
    obtain ⟨i, hi, q⟩ := List.getElem_of_mem one
    have := mx (i, L + 1 - 1) (List.mem_map.2 ⟨(1, i), List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hi, q]; simp⟩, rfl⟩)
    simp only at this; omega
  have p11 : 2 ^ L ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) h11
  have hp : 2 ^ (2 ^ L - T').log2 = 2 ^ L - T' := by
    obtain ⟨k, q⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (n := 2 ^ L - T') (by omega)).1 (by simp at h1; exact h1.2)
    rw [q, Nat.log2_two_pow]
  have low : (2 ^ L - T').log2 < L := (Nat.log2_lt (by omega)).2 (by omega)
  have z : ∀ r, 11 < r → r ≤ 15 → cnt wd r = 0 := fun r r1 r2 => by
    rcases Nat.eq_zero_or_pos (cnt wd r) with h | h
    · exact h
    have := Huff.acc_ge (R := cnt wd) (show 1 < r by omega) r2
    have := Nat.mul_le_mul_right (2 ^ (r - 1)) h
    have : 2 ^ 11 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have two : 2 ≤ cnt (wd ++ [x]) 1 := by
    have s := Huff.acc_one (R := cnt wd) (Q := cnt (wd ++ [x])) (n := 15) (lw := x) (fun r => by rw [Huff.cnt_append, Huff.cnt_one]) (by omega) (by omega)
    obtain ⟨k, d⟩ := Huff.acc_rest (R := cnt (wd ++ [x])) (m := 1) (n := 15) (by omega)
    rw [s, ← t2, show x - 1 = (2 ^ L - T').log2 by omega, hp] at d
    have a1 : acc (cnt (wd ++ [x])) 1 = cnt (wd ++ [x]) 1 := by simp [acc]
    have p : 0 < cnt (wd ++ [x]) 1 := List.count_pos_iff.2 one
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [a1] at d; omega
  exact ⟨_, L, (Huff.whole_of t2 z (fun w hw => by have := lo w hw; omega) h0 hL.symm h11 hx.symm hp two).1, one, by simp; omega⟩

variable {c : Cursor}
theorem readByte_back {x : UInt8 × Cursor} (e : c.readByte = .ok x) : left c = x.1.toNat :: left x.2 := by
  cases hl : left c with
  | nil =>
    have : (nums c.bytes).length ≤ c.pos := List.drop_eq_nil_iff.1 hl
    rw [nums_length] at this
    unfold Cursor.readByte at e
    rw [getElem?_neg c.bytes c.pos (Nat.not_lt.2 this)] at e; cases e
  | cons v t =>
    obtain ⟨y, y1, y2, y3⟩ := readByte_ok hl
    obtain rfl := Except.ok.inj (y2.symm.trans e)
    simp only [y1, y3]
theorem readBytes_back {n : Nat} {x : ByteArray × Cursor} (e : c.readBytes n = .ok x) : n ≤ (left c).length ∧ nums x.1 = (left c).take n ∧ left x.2 = (left c).drop n := by
  by_cases h : n ≤ (left c).length
  · obtain ⟨y, y1, y2, y3⟩ := readBytes_ok (n := n) (List.take_append_drop n (left c)).symm (List.length_take_of_le h)
    obtain rfl := Except.ok.inj (y2.symm.trans e)
    exact ⟨h, y1, y3⟩
  · unfold Cursor.readBytes at e
    rw [ite_eq_left (by rw [remaining_eq]; omega)] at e; cases e

theorem halves_take : ∀ (l : List Nat) (n : Nat), halves (l.take n) = (halves l).take (2 * n)
  | [], n => by simp [halves]
  | b :: l, 0 => by simp [halves]
  | b :: l, n + 1 => by
    rw [List.take_succ_cons, show halves (b :: l.take n) = b / 16 :: b % 16 :: halves (l.take n) from rfl, halves_take l n, show halves (b :: l) = b / 16 :: b % 16 :: halves l from rfl,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.take_succ_cons, List.take_succ_cons]

theorem turns_low {t : Nat → Cell} {P : Nat → Prop} {m : Nat} (h : ∀ s, P s → (t s).sym < m ∧ ∀ bs, P ((t s).base + value (t s).bits bs)) : ∀ {room a b : Nat} {bs : List Bool} {ws : List Nat}, P a → P b → turns t a b bs room = some ws → ∀ w ∈ ws, w < m
  | 0, _, _, _, _, _, _, e, _, _ | 1, _, _, _, _, _, _, e, _, _ => by simp [turns] at e
  | room + 2, a, b, bs, ws, ha, hb, e, w, hw => by
    by_cases q : bs.length < (t a).bits
    · rw [turns_end q] at e; cases e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact (h a ha).1
      · exact (h b hb).1
    · rw [turns_step (Nat.not_lt.1 q)] at e
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
      rcases List.mem_cons.1 hw with rfl | hw
      · exact (h a ha).1
      · exact turns_low h hb ((h a ha).2 _) hv w hw

/-- The stream behind the table: upstream reads the weights that we say are there. -/
theorem weights_stream {L n : Nat} {cs : List Int} {ws : List Nat} (y : ByteArray) (v : Valid L cs) (h12 : cs.length ≤ 12) :
    (∃ out, (BackwardBits.fromBytes .fseWeights (y.extract n y.size) >>= fun r => (table L cs).decodeInterleaved2 r 255) = .ok out ∧ out.map (·.toNat) = ws) ↔
      ((nums y).drop n).getLast?.getD 0 ≠ 0 ∧ 2 * L ≤ (backward ((nums y).drop n)).length ∧
      (let bs := backward ((nums y).drop n); turns (cell L cs) (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) 255 = some ws) := by
  have z : nums (y.extract n y.size) = (nums y).drop n := by rw [nums_extract]; exact List.take_of_length_le (by rw [List.length_drop, nums_length]; exact Nat.le_refl _)
  rw [fromBytes_eq, z, List.getLastD_eq_getLast?]
  by_cases mark : ((nums y).drop n).getLast?.getD 0 = 0
  · rw [ite_eq_left mark]; exact ⟨(fun ⟨_, e, _⟩ => by cases e), fun h => absurd mark h.1⟩
  rw [ite_eq_right mark]
  have bw := backward_eq (l := (nums y).drop n) (fun b hb => nums_lt y b (List.mem_of_mem_drop hb)) (by rw [List.getLastD_eq_getLast?]; exact mark)
  have E := weights_eq v ⟨y.extract n y.size, Huff.start ((nums y).drop n), .fseWeights⟩
  simp only [z, ← bw] at E
  have bl : (backward ((nums y).drop n)).length = Huff.start ((nums y).drop n) := by rw [bw, below_length]
  have byte : ∀ ws, turns (cell L cs) (value L (backward ((nums y).drop n))) (value L ((backward ((nums y).drop n)).drop L)) ((backward ((nums y).drop n)).drop (2 * L)) 255 = some ws → (ws.map (·.toUInt8)).map (·.toNat) = ws := fun ws h => by
    have := turns_low (P := (· < 2 ^ L)) (m := cs.length) (fun s hs => ⟨(v.symbol_ok hs).1, fun bs => next_lt v hs bs⟩) value_lt value_lt h
    rw [List.map_map]
    refine (List.map_congr_left fun w hw => ?_).trans (List.map_id _)
    have := this w hw
    simp only [Function.comp_apply, id, Nat.toUInt8, UInt8.toNat_ofNat']; omega
  show (∃ out, (table L cs).decodeInterleaved2 _ 255 = .ok out ∧ _) ↔ _
  by_cases l : 2 * L ≤ Huff.start ((nums y).drop n)
  · rw [ite_eq_left l] at E
    simp only [bl]
    constructor
    · rintro ⟨out, e, rfl⟩
      refine ⟨mark, l, ?_⟩
      revert E
      cases q : turns (cell L cs) (value L (backward ((nums y).drop n))) (value L ((backward ((nums y).drop n)).drop L)) ((backward ((nums y).drop n)).drop (2 * L)) 255 with
      | none => rintro ⟨_, h⟩; rw [h] at e; cases e
      | some us => intro h; obtain rfl := Except.ok.inj (h.symm.trans e); rw [byte us q]
    · rintro ⟨-, -, q⟩
      rw [q] at E
      exact ⟨_, E, byte ws q⟩
  · rw [ite_eq_right l] at E
    obtain ⟨_, h⟩ := E
    exact ⟨(fun ⟨_, e, _⟩ => by rw [h] at e; cases e), fun h => absurd (bl ▸ h.2.1) l⟩

/-- If fewer than two codes are used, one of them has all cells. -/
theorem one_all : ∀ {c : List Int}, (c.filter (· ≠ 0)).length < 2 → 0 < (c.map cells).sum → ∃ i, i < c.length ∧ cells (c.getD i 0) = (c.map cells).sum
  | [], _, h => by simp at h
  | x :: c, h, p => by
    by_cases z : x = 0
    · subst z
      have c0 : cells 0 = 0 := rfl
      rw [List.map_cons, List.sum_cons, c0, Nat.zero_add] at p ⊢
      obtain ⟨i, h1, h2⟩ := one_all (c := c) (by simpa using h) p
      exact ⟨i + 1, by simpa using h1, by simpa using h2⟩
    · have f : (c.filter (· ≠ 0)).length = 0 := by rw [List.filter_cons_of_pos (by simpa using z), List.length_cons] at h; omega
      have a : (c.map cells).sum = 0 := by
        have : ∀ y ∈ c, y = 0 := fun y hy => by simpa using List.filter_eq_nil_iff.1 (List.eq_nil_of_length_eq_zero f) y hy
        clear h p f
        induction c with
        | nil => rfl
        | cons y c ih => rw [List.map_cons, List.sum_cons, ih fun u hu => this u (List.mem_cons_of_mem _ hu), this y (List.mem_cons_self ..)]; rfl
      exact ⟨0, by simp, by rw [List.map_cons, List.sum_cons, a]; rfl⟩

theorem unpacks : Unpacks := by
  intro bs rest t
  have l0 : left ⟨bs, 0⟩ = nums bs := rfl
  constructor
  · rintro ⟨c, e, rfl⟩
    rw [rest_eq]
    unfold Huffman.decodeHeader at e
    obtain ⟨⟨x, c1⟩, e1, e⟩ := bind_back e
    have h1 := readByte_back e1
    rw [l0] at h1
    simp only at e h1
    split at e
    · rename_i big
      obtain ⟨⟨y, c2⟩, e2, e⟩ := bind_back e
      obtain ⟨g1, g2, g3⟩ := readBytes_back e2
      simp only [← Array.forIn_toList] at e g2 g3
      obtain ⟨w, e3, e⟩ := bind_back e
      obtain rfl := Except.ok.inj ((halves_ok _ _).symm.trans e3)
      obtain ⟨t', e4, e⟩ := bind_back e
      cases e
      obtain ⟨z, C⟩ := built_back e4
      refine ⟨_, ⟨x.toNat, left c1, _, h1, C, ?_, g3⟩, fun L c n h => by rw [h1] at h; simp only [List.headD_cons] at h; omega, by rw [List.dropLast_concat]; exact e4⟩
      rw [List.dropLast_concat, List.nil_append, show y.data.toList.map (·.toNat) = _ from g2, show ((left c1).take ((x.toNat - 127 + 1) / 2)).flatMap _ = _ from halves_take _ _, List.take_take, Nat.min_eq_left (by omega)]
      exact .direct big g1
    · rename_i small
      obtain ⟨⟨y, c2⟩, e2, e⟩ := bind_back e
      obtain ⟨g1, g2, g3⟩ := readBytes_back e2
      simp only at e g2 g3
      obtain ⟨⟨T, r⟩, e3, e⟩ := bind_back e
      obtain ⟨L, cs, P, hL, hc, B, sole⟩ := describe_back (by decide) e3
      obtain ⟨-, rfl⟩ := (Builds.fse P.valid B).kept
      have hc : cs.length ≤ 12 := hc
      have hL : L ≤ 6 := hL
      simp only at e
      obtain ⟨R, e5, e⟩ := bind_back e
      obtain ⟨out, e6, e⟩ := bind_back e
      obtain ⟨t', e4, e⟩ := bind_back e
      cases e
      obtain ⟨z, C⟩ := built_back e4
      obtain ⟨m1, m2, m3⟩ := (weights_stream y P.valid hc).1 ⟨out, (then_ok e5).trans e6, rfl⟩
      rw [g2] at P m1 m2 m3 sole
      refine ⟨_, ⟨x.toNat, left c1, _, h1, C, ?_, g3⟩, fun L' c' n' h P' _ => ?_, by rw [List.dropLast_concat]; exact e4⟩
      · rw [List.dropLast_concat]
        exact .fse (by omega) g1 hL (by omega) P m1 m2 m3
      · rw [h1] at P'
        obtain ⟨-, rfl, -⟩ := sole L' c' n' P'
        exact hc
  · rintro ⟨ws, ⟨h, tl, used, h1, C, w, rfl⟩, N, B⟩
    obtain ⟨x, x1, x2, x3⟩ := readByte_ok (l0.trans h1)
    subst x1
    generalize ws.dropLast = wd at w B
    cases w with
    | direct big g =>
      obtain ⟨y, y1, y2, y3⟩ := readBytes_ok (n := (x.toNat - 127 + 1) / 2) (x3.trans (List.take_append_drop _ tl).symm) (List.length_take_of_le g)
      refine ⟨_, ?_, (rest_eq _).trans y3⟩
      unfold Huffman.decodeHeader
      refine (then_ok x2).trans ?_
      simp only
      rw [ite_eq_left big]
      refine (then_ok y2).trans ?_
      simp only [← Array.forIn_toList]
      refine (then_ok (halves_ok _ _)).trans ?_
      rw [List.nil_append, show y.data.toList.map (·.toNat) = _ from y1, show (tl.take ((x.toNat - 127 + 1) / 2)).flatMap _ = _ from halves_take _ _, List.take_take, Nat.min_eq_left (by omega)]
      exact (then_ok B).trans rfl
    | @fse L cs n _ s1 s2 hL hc P m1 m2 m3 =>
      obtain ⟨y, y1, y2, y3⟩ := readBytes_ok (n := x.toNat) (x3.trans (List.take_append_drop _ tl).symm) (List.length_take_of_le s2)
      rw [← y1] at P m1 m2 m3
      have ys : y.size = x.toNat := by rw [← nums_length, y1, List.length_take_of_le s2]
      have ln : n < x.toNat := by
        refine Nat.lt_of_not_le fun q => m1 ?_
        rw [List.drop_eq_nil_of_le (by rw [nums_length, ys]; exact q)]; rfl
      have h12 := N L cs n (by rw [h1]; exact s1) (by rw [h1]; exact y1 ▸ P) (by rw [h1]; exact ln)
      have two : 2 ≤ (cs.filter (· ≠ 0)).length := Nat.le_of_not_lt fun few => by
        obtain ⟨i, i1, i2⟩ := one_all few (by rw [P.valid.sum]; exact Nat.two_pow_pos L)
        have := m3
        simp only [alone_none P.valid i1 (i2.trans P.valid.sum) value_lt value_lt] at this
        cases this
      obtain ⟨r, r1, r2, -⟩ := describe (k := .fseWeights) (top := 6) (m := 11) P hL h12 two
      obtain ⟨out, o1, o2⟩ := (weights_stream y P.valid h12).2 ⟨m1, m2, m3⟩
      obtain ⟨R, o3, o4⟩ := bind_back o1
      refine ⟨_, ?_, (rest_eq _).trans y3⟩
      unfold Huffman.decodeHeader
      refine (then_ok x2).trans ?_
      simp only
      rw [ite_eq_right (by omega)]
      refine (then_ok y2).trans ((then_ok r1).trans ?_)
      simp only [r2]
      refine (then_ok o3).trans ((then_ok o4).trans ?_)
      simp only [o2]
      exact (then_ok B).trans rfl
end Zstd.Upstream
