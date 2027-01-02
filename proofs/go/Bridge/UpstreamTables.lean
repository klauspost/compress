import TCB.Upstream
import Bridge.InputFacts
import Zstd.Fse.Table
import Bridge.WeightRead
import Bridge.OneBlock
import Bridge.WeightInput
import Bridge.CodedFacts
import Bridge.KeyFacts
/-! Upstream's bit readers and tables mean what ours do: FSE tables, their descriptions, and Huffman tables. `TCB/Upstream.lean` says what this is for. -/
namespace Zstd.Upstream
open Zstd.Bits

theorem nums_length (b : ByteArray) : (nums b).length = b.size := by rw [nums, List.length_map]; rfl
theorem nums_lt (b : ByteArray) : ∀ v ∈ nums b, v < 256 := by
  intro v hv; simp only [nums, List.mem_map] at hv; obtain ⟨x, _, rfl⟩ := hv; exact x.toNat_lt
theorem nums_get (b : ByteArray) (i : Nat) : (nums b).getD i 0 = match b[i]? with | some x => x.toNat | none => 0 := by
  have h : b[i]? = b.data.toList[i]? := by
    rw [Array.getElem?_toList]; by_cases h : i < b.size
    · rw [getElem?_pos b i h, getElem?_pos b.data i h]; rfl
    · rw [getElem?_neg b i h, getElem?_neg b.data i h]
  rw [h, nums, List.getD_eq_getElem?_getD, List.getElem?_map]; cases b.data.toList[i]? <;> rfl

theorem stream_bit : ∀ (l : List Nat), (∀ v ∈ l, v < 256) → ∀ i, Huff.stream l / 2 ^ i % 2 = l.getD (i / 8) 0 / 2 ^ (i % 8) % 2
  | [], _, i => by simp [Huff.stream]
  | b :: t, h, i => by
    have hb := h b (List.mem_cons_self ..)
    rw [Huff.stream]
    by_cases hi : i < 8
    · rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, List.getD_cons_zero]
      have e : (256 : Nat) = 2 ^ i * (2 * 2 ^ (7 - i)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; rw [show i + (7 - i).succ = 8 by omega]
      rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, show (2 ^ 8 : Nat) = 256 from rfl, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add,
        stream_bit t (fun v hv => h v (List.mem_cons_of_mem _ hv)) j, show (8 + j) / 8 = j / 8 + 1 by omega, show (8 + j) % 8 = j % 8 by omega, List.getD_cons_succ]

theorem bitAt_eq (b : ByteArray) (i : Nat) : bitAt b i = Huff.stream (nums b) / 2 ^ i % 2 := by
  rw [stream_bit _ (nums_lt b), nums_get, bitAt]; cases b[i / 8]? with
  | none => simp
  | some x => exact congrArg (· % 2) (Nat.shiftRight_eq_div_pow ..)

theorem bitFieldAt_eq (b : ByteArray) : ∀ n i, bitFieldAt b i n = Huff.stream (nums b) / 2 ^ i % 2 ^ n
  | 0, i => by simp [bitFieldAt, Nat.mod_one]
  | n + 1, i => by
    rw [bitFieldAt, bitFieldAt_eq b n, bitAt_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mod_mul]

/-- Reading backward is `Seq.take`. -/
theorem readValue_eq (r : BackwardBits) (n : Nat) : r.readValue n = match Seq.take (Huff.stream (nums r.bytes)) r.remaining n with
    | some (v, p) => .ok (v, { r with remaining := p })
    | none => .error (.streamTruncated r.stream) := by
  unfold BackwardBits.readValue Seq.take
  by_cases h : n ≤ r.remaining
  · rw [ite_eq_right (by omega), ite_eq_left h]
    simp [BackwardBits.peekValue, BackwardBits.consume, Nat.min_eq_left h, bitFieldAt_eq, pure, Except.pure]
  · rw [ite_eq_left (by omega), ite_eq_right h]

/-- And where a stream starts. -/
theorem fromBytes_eq (k : StreamKind) (b : ByteArray) : BackwardBits.fromBytes k b =
    if (nums b).getLastD 0 = 0 then .error .missingEndMark else .ok ⟨b, Huff.start (nums b), k⟩ := by
  have e : (nums b).getLastD 0 = (nums b).getD ((nums b).length - 1) 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have s : Huff.start (nums b) = 8 * (b.size - 1) + Nat.log2 ((nums b).getLastD 0) := by rw [Huff.start, nums_length]
  rw [s, e, nums_length, nums_get]; unfold BackwardBits.fromBytes
  by_cases h : b.size = 0
  · rw [ite_eq_left h, getElem?_neg b _ (by omega)]; simp
  · rw [ite_eq_right h, getElem?_pos b (b.size - 1) (by omega)]
    generalize b[b.size - 1] = x
    by_cases hx : x = 0
    · subst hx; simp
    · have : x.toNat ≠ 0 := fun h => hx (UInt8.toNat_inj.mp h)
      simp only [this, ite_false]; rw [Nat.mul_comm]
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Seq Zstd.Written Zstd.Dec

/-- Upstream's table `t` has the cells `T` for the part `p`, `2 ^ L` of them. -/
structure Alike (p : Part) (t : Fse.Table) (L : Nat) (T : Nat → Seq.Cell) : Prop where
  log : t.accuracyLog = L
  cells : ∀ u, u < 2 ^ L → ∃ e, t.entry u = .ok e ∧ e.numBits = (T u).bits ∧ e.baseline = (T u).next ∧ (T u).next + 2 ^ (T u).bits ≤ 2 ^ L ∧ row p e.symbol = some ((T u).base, (T u).extra)

theorem ll_info {k b e : Nat} (h : row .ll k = some (b, e)) : Sequences.literalLengthCodeInfo k = .ok ⟨b, e⟩ := by
  have l : k < 36 := by
    simp only [row] at h; split at h
    · omega
    · have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
  have : ∀ k < 36, (match Sequences.literalLengthCodeInfo k with | .ok c => some (c.baseline, c.bitCount) | .error _ => none) = row .ll k := by decide
  have := (this k l).trans h; split at this
  · rename_i c hc; cases this; exact hc
  · cases this
theorem ml_info {k b e : Nat} (h : row .ml k = some (b, e)) : Sequences.matchLengthCodeInfo k = .ok ⟨b, e⟩ := by
  have l : k < 53 := by
    simp only [row] at h; split at h
    · omega
    · have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
  have : ∀ k < 53, (match Sequences.matchLengthCodeInfo k with | .ok c => some (c.baseline, c.bitCount) | .error _ => none) = row .ml k := by decide
  have := (this k l).trans h; split at this
  · rename_i c hc; cases this; exact hc
  · cases this
theorem off_info {k b e : Nat} (h : row .off k = some (b, e)) : k = e ∧ b = 2 ^ e := by
  simp only [row] at h; split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

abbrev Loop := Nat × Nat × Nat × BackwardBits × Array Sequences.Sequence
/-- What upstream does for sequence `i`. -/
def body (a b c : Fse.Table) (n i : Nat) (s : Loop) : DecodeResult (ForInStep Loop) := do
  let v ← a.entry s.1
  let v3 ← b.entry s.2.1
  let v4 ← c.entry s.2.2.1
  let v5 ← Sequences.literalLengthCodeInfo v.symbol
  let v6 ← Sequences.matchLengthCodeInfo v4.symbol
  let v7 ← s.2.2.2.1.readValue v3.symbol
  let v8 ← v7.2.readValue v6.bitCount
  let v9 ← v8.2.readValue v5.bitCount
  if i + 1 < n then
    let w ← v.updateState v9.2
    let w1 ← v4.updateState w.2
    let w2 ← v3.updateState w1.2
    return .yield (w.1, w2.1, w1.1, w2.2, s.2.2.2.2.push ⟨v5.baseline + v9.1, 1 <<< v3.symbol + v7.1, v6.baseline + v8.1⟩)
  else return .yield (s.1, s.2.1, s.2.2.1, v9.2, s.2.2.2.2.push ⟨v5.baseline + v9.1, 1 <<< v3.symbol + v7.1, v6.baseline + v8.1⟩)

theorem update_eq (e : Fse.Entry) (r : BackwardBits) : e.updateState r = match take (Huff.stream (nums r.bytes)) r.remaining e.numBits with
    | some (v, p) => .ok (e.baseline + v, { r with remaining := p })
    | none => .error (.streamTruncated r.stream) := by
  have h := readValue_eq r e.numBits
  unfold BackwardBits.readValue at h; unfold Fse.Entry.updateState
  by_cases c : r.remaining < e.numBits
  · simp only [c, ite_true] at h ⊢; cases q : take (Huff.stream (nums r.bytes)) r.remaining e.numBits <;> rw [q] at h
    · cases h
  · simp only [c, ite_false] at h ⊢; cases q : take (Huff.stream (nums r.bytes)) r.remaining e.numBits <;> rw [q] at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1, h.2]

section
variable {a b c : Fse.Table} {log : Part → Nat} {T : Part → Nat → Seq.Cell} {bs : ByteArray} {k : StreamKind}
local notation "N" => Huff.stream (nums bs)
/-- Upstream is between two sequences where we are. -/
def Stands (log : Part → Nat) (T : Part → Nat → Seq.Cell) (bs : ByteArray) (k : StreamKind) (x : (Part → Seq.Cell) × Nat) (s : Loop) : Prop :=
  ∃ u : Part → Nat, (∀ p, u p < 2 ^ log p ∧ x.1 p = T p (u p)) ∧ s.1 = u .ll ∧ s.2.1 = u .off ∧ s.2.2.1 = u .ml ∧ s.2.2.2.1 = ⟨bs, x.2, k⟩
def conv (v : Part → Nat) : Sequences.Sequence := ⟨v .ll, v .off, v .ml⟩

theorem take_lt {M p n v q : Nat} (h : take M p n = some (v, q)) : v < 2 ^ n := by
  unfold take at h; split at h <;> cases h; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem body_eq (ha : Alike .ll a (log .ll) (T .ll)) (hb : Alike .off b (log .off) (T .off)) (hc : Alike .ml c (log .ml) (T .ml)) {n i : Nat} {x : (Part → Seq.Cell) × Nat} {s : Loop}
    (h : Stands log T bs k x s) : match Seq.nums N x.1 x.2 with
      | none => ∃ e, body a b c n i s = .error e
      | some (v, p) => if i + 1 < n then match states T N x.1 p with
          | none => ∃ e, body a b c n i s = .error e
          | some y => ∃ s', body a b c n i s = .ok (.yield s') ∧ Stands log T bs k y s' ∧ s'.2.2.2.2 = s.2.2.2.2.push (conv v)
        else ∃ s', body a b c n i s = .ok (.yield s') ∧ Stands log T bs k (x.1, p) s' ∧ s'.2.2.2.2 = s.2.2.2.2.push (conv v) := by
  obtain ⟨x, P⟩ := x; obtain ⟨s1, s2, s3, r, l⟩ := s
  obtain ⟨u, hu, rfl, rfl, rfl, h4⟩ := h
  simp only at h4 hu; subst h4
  obtain ⟨ea, a1, a2, a3, a4, a5⟩ := ha.cells _ (hu .ll).1
  obtain ⟨eb, b1, b2, b3, b4, b5⟩ := hb.cells _ (hu .off).1
  obtain ⟨ec, c1, c2, c3, c4, c5⟩ := hc.cells _ (hu .ml).1
  obtain ⟨b6, b7⟩ := off_info b5
  have X := fun p => (hu p).2
  unfold body Seq.nums
  simp only [a1, b1, c1, ll_info a5, ml_info c5, readValue_eq, bind, Except.bind, Option.bind, pure, Except.pure, X, b6]
  cases t1 : take N P (T .off (u .off)).extra with
  | none => exact ⟨_, rfl⟩
  | some v1 =>
  simp only
  cases t2 : take N v1.2 (T .ml (u .ml)).extra with
  | none => exact ⟨_, rfl⟩
  | some v2 =>
  simp only
  cases t3 : take N v2.2 (T .ll (u .ll)).extra with
  | none => exact ⟨_, rfl⟩
  | some v3 =>
  simp only
  by_cases hi : i + 1 < n
  · simp only [hi, ite_true, update_eq, a2, a3, b2, b3, c2, c3, states, bind, Option.bind, X]
    cases t4 : take N v3.2 (T .ll (u .ll)).bits with
    | none => exact ⟨_, rfl⟩
    | some v4 =>
    simp only
    cases t5 : take N v4.2 (T .ml (u .ml)).bits with
    | none => exact ⟨_, rfl⟩
    | some v5 =>
    simp only
    cases t6 : take N v5.2 (T .off (u .off)).bits with
    | none => exact ⟨_, rfl⟩
    | some v6 =>
    have l4 := take_lt t4; have l5 := take_lt t5; have l6 := take_lt t6
    refine ⟨_, rfl, ⟨fun | .ll => (T .ll (u .ll)).next + v4.1 | .ml => (T .ml (u .ml)).next + v5.1 | .off => (T .off (u .off)).next + v6.1, ?_, rfl, rfl, rfl, rfl⟩, ?_⟩
    · intro p; cases p <;> exact ⟨by simp only; omega, rfl⟩
    · simp only [conv, Nat.one_shiftLeft, b7]
  · simp only [hi, ite_false]
    refine ⟨_, rfl, ⟨u, hu, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp only [conv, Nat.one_shiftLeft, b7]

/-- The numbers of `n` sequences, as `all` reads them, with the offsets as they are written. -/
def raws (T : Part → Nat → Seq.Cell) (M : Nat) : Nat → (Part → Seq.Cell) × Nat → Option (List Num × Nat)
  | 0, x => some ([], x.2)
  | n + 1, x => (Seq.nums M x.1 x.2).bind fun v => (if n = 0 then some (x.1, v.2) else states T M x.1 v.2).bind fun y => (raws T M n y).map fun z => (⟨v.1 .ll, v.1 .ml, v.1 .off⟩ :: z.1, z.2)
def conv' (q : Num) : Sequences.Sequence := ⟨q.ll, q.off, q.ml⟩

/-- How a run of the loop from `s` ends, if `raws` gives `o`. -/
def Ends (bs : ByteArray) (k : StreamKind) (s : Loop) (run : DecodeResult Loop) (o : Option (List Num × Nat)) : Prop := match o with
  | none => ∃ e, run = .error e
  | some (l, p) => ∃ s', run = .ok s' ∧ s'.2.2.2.1 = ⟨bs, p, k⟩ ∧ s'.2.2.2.2 = s.2.2.2.2 ++ (l.map conv').toArray

theorem loop_eq (ha : Alike .ll a (log .ll) (T .ll)) (hb : Alike .off b (log .off) (T .off)) (hc : Alike .ml c (log .ml) (T .ml)) {n : Nat} :
    ∀ (m i : Nat) (x : (Part → Seq.Cell) × Nat) (s : Loop), i + m = n → Stands log T bs k x s → Ends bs k s (forIn (List.range' i m) s (body a b c n)) (raws T N m x)
  | 0, i, x, s, _, h => by
    obtain ⟨_, _, _, _, _, h⟩ := h
    exact ⟨s, rfl, h, by simp⟩
  | m + 1, i, x, s, hm, h => by
    have B := body_eq ha hb hc (n := n) (i := i) h
    rw [raws, List.range'_succ, List.forIn_cons]
    cases hv : Seq.nums N x.1 x.2 with
    | none => rw [hv] at B; obtain ⟨e, B⟩ := B; exact ⟨e, by rw [B]; rfl⟩
    | some v =>
      rw [hv] at B; simp only [Option.bind_some] at B ⊢
      have go : ∀ y s', body a b c n i s = .ok (.yield s') → Stands log T bs k y s' → s'.2.2.2.2 = s.2.2.2.2.push (conv v.1) →
          Ends bs k s (forIn (List.range' (i + 1) m) s' (body a b c n)) ((raws T N m y).map fun z => (⟨v.1 .ll, v.1 .ml, v.1 .off⟩ :: z.1, z.2)) := fun y s' B1 B2 B3 => by
        have R := loop_eq ha hb hc (n := n) m (i + 1) y s' (by omega) B2
        cases hr : raws T N m y with
        | none => rw [hr] at R; exact R
        | some z =>
          rw [hr] at R; obtain ⟨s2, r1, r2, r3⟩ := R
          exact ⟨s2, r1, r2, by rw [r3, B3]; simp [conv, conv']⟩
      by_cases h0 : m = 0
      · rw [ite_eq_right (by omega)] at B; obtain ⟨s', B1, B2, B3⟩ := B
        rw [ite_eq_left h0, B1]; exact go _ s' B1 B2 B3
      · rw [ite_eq_left (by omega)] at B
        cases hs : states T N x.1 v.2 with
        | none => rw [hs] at B; obtain ⟨e, B⟩ := B; rw [ite_eq_right h0]; exact ⟨e, by rw [B]; rfl⟩
        | some y => rw [hs] at B; obtain ⟨s', B1, B2, B3⟩ := B; rw [ite_eq_right h0, B1]; exact go y s' B1 B2 B3
end

theorem init_eq {p : Part} {t : Fse.Table} {L : Nat} {T : Nat → Seq.Cell} (h : Alike p t L T) (r : BackwardBits) : t.initState r = match take (Huff.stream (nums r.bytes)) r.remaining L with
    | some (v, p) => .ok (v, { r with remaining := p })
    | none => .error (.streamTruncated r.stream) := by
  have := h.log; cases t with
  | rle s => simp only [Fse.Table.accuracyLog] at this; subst this; simp [take, Fse.Table.initState, Nat.mod_one]
  | normal l e => simp only [Fse.Table.accuracyLog] at this; subst this; exact readValue_eq r _

/-- What `sequences` reads, before it asks what the offsets mean. -/
def reads (T : Part → Nat → Seq.Cell) (log : Part → Nat) (inn : List Nat) (n : Nat) : Option (List Num) := if inn.getLastD 0 = 0 then none else
  (begin' T (Huff.stream inn) log (Huff.start inn)).bind fun s => (raws T (Huff.stream inn) n s).bind fun x => if x.2 = 0 then some x.1 else none

/-- **Upstream reads the same numbers.** -/
theorem sequences_eq {a b c : Fse.Table} {log : Part → Nat} {T : Part → Nat → Seq.Cell} (ha : Alike .ll a (log .ll) (T .ll)) (hb : Alike .off b (log .off) (T .off)) (hc : Alike .ml c (log .ml) (T .ml))
    (bs : ByteArray) (n : Nat) : match reads T log (nums bs) n with
      | none => ∃ e, (BackwardBits.fromBytes .sequences bs).bind (fun r => Sequences.decodeSequences a b c r n) = .error e
      | some l => (BackwardBits.fromBytes .sequences bs).bind (fun r => Sequences.decodeSequences a b c r n) = .ok (l.map conv').toArray := by
  rw [fromBytes_eq, reads]
  by_cases h0 : (nums bs).getLastD 0 = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; exact ⟨_, rfl⟩
  rw [ite_eq_right h0, ite_eq_right h0]
  have E : ∀ r, Sequences.decodeSequences a b c r n = (a.initState r).bind fun v => (b.initState v.2).bind fun v1 => (c.initState v1.2).bind fun v2 =>
      (forIn (List.range' 0 n) (v.1, v1.1, v2.1, v2.2, (Array.mkEmpty n : Array Sequences.Sequence)) (body a b c n)).bind fun s =>
        if s.2.2.2.1.remaining = 0 then Except.ok s.2.2.2.2 else Except.error (.streamNotConsumed .sequences) := fun r => by
    unfold Sequences.decodeSequences
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind, pure, Except.pure]
    have : [:n].size = n := by simp [Std.Legacy.Range.size]
    rw [this]
    refine congrArg _ (funext fun v => congrArg _ (funext fun v1 => congrArg _ (funext fun v2 => congrArg _ (funext fun s => ?_))))
    by_cases h : s.2.2.2.1.remaining = 0 <;> simp [BackwardBits.isExhausted, h, throw, throwThe, MonadExceptOf.throw, Except.bind]
  simp only [Except.bind]; rw [E]; simp only [init_eq ha, init_eq hb, init_eq hc, begin', bind, Option.bind, Except.bind]
  generalize hN : Huff.stream (nums bs) = M; generalize Huff.start (nums bs) = P
  cases t1 : take M P (log .ll) with
  | none => exact ⟨_, rfl⟩
  | some v1 =>
  simp only [hN]
  cases t2 : take M v1.2 (log .off) with
  | none => exact ⟨_, rfl⟩
  | some v2 =>
  simp only [hN]
  cases t3 : take M v2.2 (log .ml) with
  | none => exact ⟨_, rfl⟩
  | some v3 =>
  simp only
  have l1 := take_lt t1; have l2 := take_lt t2; have l3 := take_lt t3
  have R := loop_eq (bs := bs) (k := .sequences) ha hb hc (n := n) n 0 (fun | .ll => T .ll v1.1 | .ml => T .ml v3.1 | .off => T .off v2.1, v3.2) (v1.1, v2.1, v3.1, ⟨bs, v3.2, .sequences⟩, Array.mkEmpty n) (by omega)
    ⟨fun | .ll => v1.1 | .ml => v3.1 | .off => v2.1, fun p => by cases p <;> exact ⟨by assumption, rfl⟩, rfl, rfl, rfl, rfl⟩
  rw [hN] at R
  generalize raws T M n _ = o at R ⊢
  cases o with
  | none => obtain ⟨e, R⟩ := R; exact ⟨e, by simp only [R]⟩
  | some z =>
    obtain ⟨s', r1, r2, r3⟩ := R; simp only [r1, r2, r3]
    by_cases hz : z.2 = 0
    · simp [hz]
    · simp only [hz, ite_false]; exact ⟨_, rfl⟩

/-! `raws` and then `resolve` are `all`. -/
theorem one_eq {T : Part → Nat → Seq.Cell} {M : Nat} {last : Bool} {x : Seq.State} : Seq.one T M last x = (Seq.nums M x.s x.p).bind fun v => (if last then some (x.s, v.2) else states T M x.s v.2).bind fun y =>
    if (offset (v.1 .off) (v.1 .ll) x.r).1 = 0 ∨ x.lits < v.1 .ll then none else some (⟨v.1 .ll, v.1 .ml, (offset (v.1 .off) (v.1 .ll) x.r).1⟩, ⟨y.2, y.1, (offset (v.1 .off) (v.1 .ll) x.r).2, x.lits - v.1 .ll⟩) := by
  unfold Seq.one; simp only [bind]
  cases Seq.nums M x.s x.p with
  | none => rfl
  | some v => cases last with
    | true => rfl
    | false => simp only [Option.bind_some, Bool.false_eq_true, ite_false]

theorem all_iff {T : Part → Nat → Seq.Cell} {M : Nat} {r : Prev} {left p : Nat} : ∀ (n : Nat) (x : (Part → Seq.Cell) × Nat) (prev : Prev) (lits : Nat) (sq : List Seq),
    (∃ s, Seq.all T M n ⟨x.2, x.1, prev, lits⟩ = some (sq, ⟨p, s, r, left⟩)) ↔ ∃ l, raws T M n x = some (l, p) ∧ resolve l prev lits = some (sq, r, left)
  | 0, x, prev, lits, sq => by
    simp only [Seq.all, raws, Option.some.injEq, Prod.mk.injEq, Seq.State.mk.injEq]
    constructor
    · rintro ⟨s, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨l, ⟨rfl, rfl⟩, h⟩; cases h; exact ⟨x.1, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, x, prev, lits, sq => by
    have e : ∀ y : (Part → Seq.Cell) × Nat, (if (n == 0) = true then some y else none) = if n = 0 then some y else none := fun y => by by_cases h : n = 0 <;> simp [h]
    have e' : ∀ v : (Part → Nat) × Nat, (if (n == 0) = true then some (x.1, v.2) else states T M x.1 v.2) = if n = 0 then some (x.1, v.2) else states T M x.1 v.2 := fun v => by by_cases h : n = 0 <;> simp [h]
    simp only [Seq.all, one_eq, raws, bind, e']
    cases Seq.nums M x.1 x.2 with
    | none => simp
    | some v =>
      simp only [Option.bind_some]
      cases (if n = 0 then some (x.1, v.2) else states T M x.1 v.2) with
      | none => simp
      | some y =>
        simp only [Option.bind_some]
        by_cases c : (offset (v.1 .off) (v.1 .ll) prev).1 = 0 ∨ lits < v.1 .ll
        · simp only [c, ite_true, Option.bind_none]
          refine ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨l, h1, h2⟩ => ?_⟩
          obtain ⟨z, hz, h1⟩ := Option.map_eq_some_iff.1 h1; cases h1
          simp only [resolve, c, ite_true] at h2; cases h2
        · simp only [c, ite_false, Option.bind_some]
          constructor
          · rintro ⟨s, h⟩
            obtain ⟨⟨z, z'⟩, hz, h⟩ := Option.bind_eq_some_iff.1 h; cases h
            obtain ⟨l, h1, h2⟩ := (all_iff n y _ _ z).1 ⟨s, hz⟩
            exact ⟨_, by rw [h1]; rfl, by simp only [resolve, c, ite_false, h2]; rfl⟩
          · rintro ⟨l, h1, h2⟩
            obtain ⟨z, hz, h1⟩ := Option.map_eq_some_iff.1 h1; cases h1
            simp only [resolve, c, ite_false] at h2
            obtain ⟨⟨w, w'⟩, hw, h2⟩ := Option.map_eq_some_iff.1 h2; cases h2
            obtain ⟨s, h⟩ := (all_iff n y _ _ w).2 ⟨z.1, hz, hw⟩
            exact ⟨s, by rw [h]; rfl⟩

theorem reads_iff {T : Part → Nat → Seq.Cell} {log : Part → Nat} {inn : List Nat} {n lits left : Nat} {prev r : Prev} {sq : List Seq} :
    (∃ s, sequences T log prev inn n lits = some (sq, ⟨0, s, r, left⟩)) ↔ ∃ l, reads T log inn n = some l ∧ resolve l prev lits = some (sq, r, left) := by
  unfold sequences reads
  by_cases h0 : inn.getLastD 0 = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; simp
  simp only [h0, ite_false, bind]
  cases begin' T (Huff.stream inn) log (Huff.start inn) with
  | none => simp
  | some s =>
    simp only [Option.bind_some]
    refine (all_iff n s prev lits sq).trans ⟨fun ⟨l, h, g⟩ => ⟨l, by rw [h]; rfl, g⟩, fun ⟨l, h, g⟩ => ⟨l, ?_, g⟩⟩
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i z0; cases h; rw [hz, ← z0]
    · cases h
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Fse (Valid cells symbol lows others lowsTo othersTo order step place)

/-- A loop that never fails, by an invariant `P` for the number of turns. -/
theorem forIn_ok {α β : Type} {f : α → β → DecodeResult (ForInStep β)} (P : Nat → β → Prop) : ∀ (l : List α) (k : Nat) (s : β),
    (∀ j (h : j < l.length) s, P (k + j) s → ∃ s', f l[j] s = .ok (.yield s') ∧ P (k + j + 1) s') → P k s → ∃ s', forIn l s f = .ok s' ∧ P (k + l.length) s'
  | [], k, s, _, h => ⟨s, rfl, h⟩
  | a :: l, k, s, st, h => by
    obtain ⟨s1, e1, h1⟩ := st 0 (by simp) s h
    obtain ⟨s2, e2, h2⟩ := forIn_ok P l (k + 1) s1 (fun j hj s hs => by
      obtain ⟨s', a, b⟩ := st (j + 1) (by simpa using hj) s (by rwa [show k + (j + 1) = k + 1 + j by omega])
      exact ⟨s', by simpa using a, by rwa [show k + 1 + j + 1 = k + (j + 1) + 1 by omega]⟩) h1
    refine ⟨s2, ?_, by rwa [List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega]⟩
    rw [List.forIn_cons]; simp only [List.getElem_cons_zero] at e1; rw [e1]; exact e2

theorem then_ok {α β : Type} {e : DecodeResult α} {a : α} (h : e = .ok a) {f : α → DecodeResult β} : (e >>= f) = f a := by rw [h]; rfl

theorem set_ok {α : Type} (a : Array α) {i : Nat} (x : α) (h : i < a.size) : a.setOrImpossible i x = .ok (a.set i x h) := by simp [Array.setOrImpossible, h]

variable {L : Nat} {c : List Int}
theorem order_nodup (h : 5 ≤ L ∧ L ≤ 9) (free : Nat) : (order (2 ^ L) free).Nodup :=
  (List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun {_ _} ha hb n e => n (Fse.place_inj h (List.mem_range.mp ha) (List.mem_range.mp hb) e))).filter _
theorem order_length (h : 5 ≤ L ∧ L ≤ 9) {free : Nat} (hf : free ≤ 2 ^ L) : (order (2 ^ L) free).length = free := by
  refine Eq.trans ?_ (Fse.cnt_all h hf)
  unfold order Fse.cnt; rw [List.filter_map, List.length_map]; rfl
theorem order_lt {free k : Nat} (h : k < (order (2 ^ L) free).length) : (order (2 ^ L) free)[k] < free := by
  have := (List.mem_filter.1 (List.getElem_mem h)).2; simpa using this
theorem symbol_order (v : Valid L c) {k : Nat} (h : k < (order (2 ^ L) (others c).length).length) : symbol (2 ^ L) c (order (2 ^ L) (others c).length)[k] = (others c).getD k 0 := by
  simp only [symbol]; rw [v.free, ite_eq_left (order_lt h), (order_nodup v.log _).idxOf_getElem k h]

/-- The cells of the lows are there. -/
def Low (L : Nat) (c : List Int) (i : Nat) (a : Array (Option Nat)) : Prop := a.size = 2 ^ L ∧ ∀ t, t < (lowsTo c i).length → a[2 ^ L - 1 - t]? = some (some (symbol (2 ^ L) c (2 ^ L - 1 - t)))
def Mid (L : Nat) (c : List Int) (n : Nat) (s : Array (Option Nat) × List Nat) : Prop := Low L c c.length s.1 ∧ s.2 = (order (2 ^ L) (others c).length).drop n ∧
  ∀ k (h : k < (order (2 ^ L) (others c).length).length), k < n → s.1[(order (2 ^ L) (others c).length)[k]]? = some (some (symbol (2 ^ L) c (order (2 ^ L) (others c).length)[k]))

theorem get_of {i : Nat} (h : i < c.length) : c.getD i 0 = c[i] := by simp [List.getD_eq_getElem?_getD, h]

theorem Mid.put (v : Valid L c) {n i : Nat} {s : Array (Option Nat) × List Nat} (m : Mid L c n s) (hn : n < (others c).length) (hi : (others c).getD n 0 = i) :
    ∃ pos rest a, s.2 = pos :: rest ∧ s.1.setOrImpossible pos (some i) = .ok a ∧ Mid L c (n + 1) (a, rest) := by
  obtain ⟨⟨sz, lo⟩, e, m⟩ := m
  have t := v.total
  have l := order_length v.log (free := (others c).length) (by omega)
  have p := order_lt (L := L) (free := (others c).length) (k := n) (by omega)
  refine ⟨_, _, _, e.trans (List.drop_eq_getElem_cons (by omega)), set_ok _ _ (by omega), ⟨by simpa using sz, fun t' ht => ?_⟩, rfl, fun k h hk => ?_⟩
  · have := show t' < (lows c).length from ht
    rw [Array.getElem?_set_ne _ (by omega)]; exact lo t' ht
  · by_cases q : k = n
    · subst q; simp only; rw [Array.getElem?_set_self, symbol_order v h, hi]
    · simp only; rw [Array.getElem?_set_ne _ (fun x => q ((order_nodup v.log _).getElem_inj.1 x).symm)]; exact m k h (by omega)

/-- After the third loop. -/
def Late (L : Nat) (c : List Int) (i : Nat) (s : Array Nat × List Fse.Entry) : Prop := s.1.size = c.length ∧
  (∀ j, j < c.length → s.1[j]? = some (cells (c.getD j 0) + ((List.range i).map (symbol (2 ^ L) c)).count j)) ∧ s.2.reverse = (List.range i).map fun u => ⟨(Fse.cell L c u).sym, (Fse.cell L c u).bits, (Fse.cell L c u).base⟩

/-- The table of `Zstd.TCB.Fse` as one of upstream's. -/
def table (L : Nat) (c : List Int) : Fse.Table := .normal L ((List.range (2 ^ L)).map fun u => ⟨(Fse.cell L c u).sym, (Fse.cell L c u).bits, (Fse.cell L c u).base⟩).toArray

theorem points : ∀ (c : List Int) (k : Nat), (forIn (m := Id) c k fun f s => ForInStep.yield (s + f.natAbs)) = k + (c.map Int.natAbs).sum
  | [], k => rfl
  | a :: c, k => by rw [List.forIn_cons]; refine (points c _).trans ?_; simp [Nat.add_assoc]
theorem points_eq (h : ∀ p ∈ c, -1 ≤ p) : Fse.probPoints c = (c.map cells).sum := by
  refine (points c 0).trans ?_
  rw [Nat.zero_add]; congr 1
  refine List.map_congr_left fun p hp => ?_
  have := h p hp; unfold cells; split <;> omega

/-- **Upstream makes the same table**, if two symbols have a cell. -/
theorem build (v : Valid L c) (two : 2 ≤ (c.filter (· ≠ 0)).length) : Fse.buildTable c L = .ok (table L c) := by
  have t := v.total
  have pw := Nat.two_pow_pos L
  have le : ∀ f ∈ c, -1 ≤ f ∧ f ≤ (2 ^ L : Nat) := fun f hf => ⟨v.least f hf, by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have := v.le hi; rw [get_of hi] at this; unfold cells at this; split at this <;> omega⟩
  -- The lows.
  obtain ⟨s1, e1, h1⟩ := forIn_ok (f := fun (x : Int × Nat) (s : Array (Option Nat) × Nat) => if (x.1 == -1) = true then do
        let a ← s.1.setOrImpossible (s.2 - 1) (some x.2)
        pure (.yield (a, s.2 - 1))
      else pure (.yield (s.1, s.2))) (fun i s => Low L c i s.1 ∧ s.2 = 2 ^ L - (lowsTo c i).length) c.zipIdx 0 (Array.replicate (2 ^ L) none, 2 ^ L)
    (fun j hj s ⟨⟨sz, lo⟩, hh⟩ => by
      have hj : j < c.length := by simpa using hj
      simp only [List.getElem_zipIdx, Nat.zero_add] at sz lo hh ⊢
      have q := (Fse.lowsTo_pre (c := c) (show j + 1 ≤ c.length by omega)).length_le
      have pre := Fse.lowsTo_pre (c := c) (show j + 1 ≤ c.length by omega)
      have l := Fse.lowsTo_succ c j
      rw [show (lowsTo c c.length) = lows c from rfl] at q pre
      by_cases z : c[j] = -1
      · rw [get_of hj, ite_eq_left z] at l
        rw [l, List.length_append, List.length_singleton] at q
        rw [ite_eq_left (by simpa using z), set_ok _ _ (by omega)]
        refine ⟨_, rfl, ⟨by simpa using sz, fun t' ht => ?_⟩, by simp only; rw [l, List.length_append, List.length_singleton]; omega⟩
        simp only
        have ht0 := ht
        rw [l, List.length_append, List.length_singleton] at ht
        by_cases r : t' = (lowsTo c j).length
        · subst r
          have : s.2 - 1 = 2 ^ L - 1 - (lowsTo c j).length := by omega
          simp only [this]; rw [Array.getElem?_set_self, v.symbol_low (by omega), Fse.getD_pre pre ht0, l, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp
        · rw [Array.getElem?_set_ne _ (by omega)]; exact lo t' (by omega)
      · rw [get_of hj, ite_eq_right z, List.append_nil] at l
        rw [ite_eq_right (by simpa using z)]
        exact ⟨_, rfl, ⟨sz, by rw [l]; exact lo⟩, by rw [l]; exact hh⟩)
    ⟨⟨by simp, fun t h => by simp [Fse.lowsTo] at h⟩, by simp [Fse.lowsTo]⟩
  simp only [List.length_zipIdx, Nat.zero_add] at h1
  -- The others.
  have ord : List.filter (fun pos => decide (pos < s1.2)) (List.map (fun k => k * (2 ^ L / 2 + 2 ^ L / 8 + 3) &&& 2 ^ L - 1) (List.range (2 ^ L))) = order (2 ^ L) (others c).length := by
    rw [h1.2, show (lowsTo c c.length) = lows c from rfl, v.free]; unfold order step
    congr 1; exact List.map_congr_left fun k _ => Nat.and_two_pow_sub_one_eq_mod _ _
  obtain ⟨s2, e2, h2⟩ := forIn_ok (f := fun (x : Int × Nat) (s : Array (Option Nat) × List Nat) => if x.1 > 0 then do
        let a ← forIn (m := DecodeResult) (List.range x.1.toNat) (s.1, s.2) fun _ s => match s.2 with
          | [] => do
            throw DecodeError.impossible
            pure (.yield (s.1, s.2))
          | pos :: rest => do
            let a ← s.1.setOrImpossible pos (some x.2)
            pure (.yield (a, rest))
        pure (.yield (a.1, a.2))
      else pure (.yield (s.1, s.2))) (fun i s => Mid L c (othersTo c i).length s) c.zipIdx 0 (s1.1, order (2 ^ L) (others c).length)
    (fun j hj s m => by
      have hj : j < c.length := by simpa using hj
      simp only [List.getElem_zipIdx, Nat.zero_add] at m ⊢
      have l : (othersTo c (j + 1)).length = (othersTo c j).length + c[j].toNat := by rw [Fse.othersTo_succ, List.length_append, List.length_replicate, get_of hj]
      by_cases z : c[j] > 0
      · rw [ite_eq_left z, l]
        obtain ⟨s', e, h⟩ := forIn_ok (f := fun (_ : Nat) (s : Array (Option Nat) × List Nat) => match s.2 with
          | [] => do
            throw DecodeError.impossible
            pure (.yield (s.1, s.2))
          | pos :: rest => do
            let a ← s.1.setOrImpossible pos (some j)
            pure (.yield (a, rest))) (fun r s => Mid L c ((othersTo c j).length + r) s) (List.range c[j].toNat) 0 (s.1, s.2)
          (fun r hr s m => by
            simp only [List.length_range, Nat.zero_add] at hr m ⊢
            obtain ⟨o1, o2⟩ := Fse.others_at (c := c) hj (r := r) (by rw [get_of hj]; exact hr)
            obtain ⟨pos, rest, a, g1, g2, g3⟩ := m.put v o2 o1
            exact ⟨(a, rest), by simp only [g1, g2]; rfl, g3⟩) m
        simp only [List.length_range, Nat.zero_add] at h
        exact ⟨s', by rw [e]; rfl, h⟩
      · rw [ite_eq_right z, l, show c[j].toNat = 0 by omega]; exact ⟨_, rfl, m⟩)
    ⟨h1.1, by simp [Fse.othersTo], fun k _ h => by simp [Fse.othersTo] at h⟩
  simp only [List.length_zipIdx, Nat.zero_add, show (othersTo c c.length) = others c from rfl] at h2
  have em : s2.2 = [] := by rw [h2.2.1]; exact List.drop_of_length_le (by rw [order_length v.log (by omega)]; exact Nat.le_refl _)
  have full : ∀ u, u < 2 ^ L → s2.1[u]? = some (some (symbol (2 ^ L) c u)) := fun u hu => by
    by_cases f : u < (others c).length
    · obtain ⟨q, hq, rfl⟩ := v.reach f
      have m : place (2 ^ L) q ∈ order (2 ^ L) (others c).length := List.mem_filter.2 ⟨List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, by simpa using f⟩
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem m
      have := h2.2.2 k hk (by rw [order_length v.log (by omega)] at hk; exact hk)
      rwa [e] at this
    · have := h2.1.2 (2 ^ L - 1 - u) (show _ < (lows c).length by omega)
      rwa [show 2 ^ L - 1 - (2 ^ L - 1 - u) = u by omega] at this
  -- The states.
  obtain ⟨s3, e3, h3⟩ := forIn_ok (f := fun (i : Nat) (s : Array Nat × List Fse.Entry) => match s2.1[i]? with
      | some (some sym) => match s.1[sym]? with
        | some next => do
          let a ← s.1.setOrImpossible sym (next + 1)
          pure (.yield (a, ⟨sym, L - Fse.highestBit next, next <<< (L - Fse.highestBit next) - 2 ^ L⟩ :: s.2))
        | none => do
          throw DecodeError.impossible
          pure (.yield (s.1, s.2))
      | _ => do
        throw DecodeError.impossible
        pure (.yield (s.1, s.2))) (Late L c) (List.range (2 ^ L)) 0 ((List.map (fun f : Int => if (f == -1) = true then 1 else f.toNat) c).toArray, [])
    (fun i hi s ⟨sz, ct, en⟩ => by
      simp only [List.length_range] at hi
      simp only [List.getElem_range, Nat.zero_add] at sz ct en ⊢
      have ok := v.symbol_ok hi
      rw [full i hi]; simp only
      rw [ct _ ok.1]; simp only
      rw [set_ok _ _ (by omega)]
      refine ⟨_, rfl, by simpa using sz, fun j hj => ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.count_append]; simp only [List.map_cons, List.map_nil]
        by_cases q : j = symbol (2 ^ L) c i
        · subst q; rw [Array.getElem?_set_self]; simp [Nat.add_assoc]
        · rw [Array.getElem?_set_ne _ (Ne.symm q), ct j hj, List.count_singleton]; simp [Ne.symm q]
      · rw [List.reverse_cons, en, List.range_succ, List.map_append]; congr 1
        simp only [List.map_cons, List.map_nil, Fse.cell, Fse.highestBit, Nat.shiftLeft_eq])
    ⟨by simp, fun j hj => by
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, List.range_zero, List.map_nil, List.count_nil, Nat.add_zero, get_of hj, cells, beq_iff_eq], by simp⟩
  simp only [List.length_range, Nat.zero_add] at h3
  unfold Fse.buildTable
  have a1 : ¬ L < Fse.minAccuracyLog := by have := v.log.1; simp only [Fse.minAccuracyLog]; omega
  have a2 : ¬ (Fse.probPoints c != 2 ^ L) = true := by rw [points_eq v.least, v.sum]; simp
  have a3 : ¬ List.countP (fun x => x != 0) c < 2 := by
    rw [List.countP_eq_length_filter]
    have : c.filter (fun x => x != 0) = c.filter (· ≠ 0) := List.filter_congr fun x _ => by by_cases h : x = 0 <;> simp [h]
    rw [this]; omega
  have a4 : ¬ (c.any fun f => decide (f < -1) || decide (f > ((2 ^ L : Nat) : Int))) = true := by
    simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_exists, not_and]
    intro f hf; have := le f hf; omega
  simp only [a1, a2, a3, a4, ite_false, Bool.false_eq_true]
  refine (then_ok e1).trans ?_
  simp only [ord]
  refine (then_ok e2).trans ?_
  simp only [em, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  refine (then_ok e3).trans ?_
  simp only [h3.2.2]; rfl
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Input
open Zstd.Fse (Valid cells)

variable {b : ByteArray} {k : StreamKind}
local notation "N" => Huff.stream (nums b)

theorem readBits_eq {p n : Nat} (h : p + n ≤ 8 * b.size) : (⟨b, p, k⟩ : ForwardBits).readBits n = .ok (N / 2 ^ p % 2 ^ n, ⟨b, p + n, k⟩) := by
  have : ¬ (⟨b, p, k⟩ : ForwardBits).bitPos + n > (⟨b, p, k⟩ : ForwardBits).totalBits := by simp only [ForwardBits.totalBits]; omega
  unfold ForwardBits.readBits; rw [ite_eq_right this, bitFieldAt_eq]

/-- One number. -/
theorem prob_eq {p most : Nat} (h1 : 1 < most) (x : Nat) (hx : x = N / 2 ^ p % 2 ^ width most) (hs : p + size most x ≤ 8 * b.size) :
    Fse.readProbability ⟨b, p, k⟩ (most - 1) = .ok ((val most x : Int) - 1, ⟨b, p + size most x, k⟩) := by
  obtain ⟨w1, w2, w3⟩ := width_of (show 1 ≤ most by omega)
  have w0 : 1 ≤ width most := by unfold width; omega
  have m1 : most - 1 + 1 = most := by omega
  have lo : N / 2 ^ p % 2 ^ (width most - 1) = x % 2 ^ (width most - 1) := by rw [hx, w3, Nat.mod_mul_left_mod]
  have hi : N / 2 ^ (p + (width most - 1)) % 2 ^ 1 = x / 2 ^ (width most - 1) := by
    rw [hx, w3, Nat.mul_comm, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.div_div_eq_div_mul]
  have xl : x < 2 ^ width most := hx ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have z := size_le (most := most) (x := x)
  unfold Fse.readProbability
  simp only [m1, Fse.highestBit, show most.log2 + 1 = width most from rfl, Nat.one_shiftLeft]
  rw [readBits_eq (by omega), lo]
  show (if x % 2 ^ (width most - 1) < short most then _ else _) = _
  by_cases c : x % 2 ^ (width most - 1) < short most
  · rw [ite_eq_left c]; simp only [val, size, ite_eq_left c]; rfl
  · have sz : size most x = width most := by unfold size; rw [ite_eq_right c]
    rw [ite_eq_right c]; rw [sz] at hs
    refine (then_ok (readBits_eq (by omega))).trans ?_
    rw [hi]; simp only [pure, Except.pure, val, sz, ite_eq_right c]
    have T := Nat.two_pow_pos (width most - 1)
    have e : x % 2 ^ (width most - 1) + (x / 2 ^ (width most - 1)) <<< (width most - 1) = x := by rw [Nat.shiftLeft_eq]; exact Nat.mod_add_div' ..
    rw [e]
    by_cases q : x < 2 ^ (width most - 1)
    · rw [ite_eq_right (by omega), ite_eq_left q]; simp only [Nat.add_assoc]; rw [Nat.sub_add_cancel w0]
    · rw [ite_eq_left (by omega), ite_eq_right q]; simp only [Nat.add_assoc]; rw [Nat.sub_add_cancel w0]; rfl

abbrev Run := ForwardBits × Nat × List Int × Nat
/-- One turn of the loop that reads how many zeros follow. -/
def zero (_ : Nat) (s : Run) : DecodeResult (ForInStep Run) := if (s.2.2.2 != 3) = true then pure (.done (s.1, s.2.1, s.2.2.1, s.2.2.2)) else do
  let x ← s.1.readBits 2
  let t ← forIn (List.range' 0 [:x.1].size) (s.2.1, s.2.2.1) fun _ s => pure (.yield (s.1 + 1, s.2 ++ [0]))
  pure (.yield (x.2, t.1, t.2, x.1))

theorem fill (n y : Nat) (f : List Int) : forIn (m := DecodeResult) (List.range' 0 [:n].size) (y, f) (fun _ s => pure (.yield (s.1 + 1, s.2 ++ [0]))) = .ok (y + n, f ++ List.replicate n 0) := by
  have sz : [:n].size = n := by simp [Std.Legacy.Range.size]
  obtain ⟨s, e, h⟩ := forIn_ok (f := fun (_ : Nat) (s : Nat × List Int) => (pure (.yield (s.1 + 1, s.2 ++ [0])) : DecodeResult _)) (fun j s => s = (y + j, f ++ List.replicate j 0)) (List.range' 0 n) 0 (y, f)
    (fun j _ s h => ⟨_, rfl, by subst h; simp [Nat.add_assoc, List.replicate_succ']⟩) (by simp)
  rw [sz, e, h]; simp

theorem zero_last {i n p y z : Nat} {f : List Int} (hz : z ≠ 3) : forIn (List.range' i n) ((⟨b, p, k⟩ : ForwardBits), y, f, z) zero = .ok (⟨b, p, k⟩, y, f, z) := by
  cases n with
  | zero => rfl
  | succ n => rw [List.range'_succ, List.forIn_cons]; unfold zero; simp [hz]; rfl

theorem zeros_eq : ∀ (z n i p y : Nat) (f : List Int), Has N p (repeats z) → p + (repeats z).length ≤ 8 * b.size → (repeats z).length ≤ 2 * n →
    ∃ r, r ≠ 3 ∧ forIn (List.range' i n) ((⟨b, p, k⟩ : ForwardBits), y, f, 3) zero = .ok (⟨b, p + (repeats z).length, k⟩, y + z, f ++ List.replicate z 0, r)
  | z, 0, i, p, y, f, _, _, h => by have := repeats_length (z := z); omega
  | z, n + 1, i, p, y, f, h, hp, hn => by
    have hl := repeats_length (z := z)
    have step : ∀ v, v < 4 → N / 2 ^ p % 2 ^ 2 = v → zero i ((⟨b, p, k⟩ : ForwardBits), y, f, 3) = .ok (.yield (⟨b, p + 2, k⟩, y + v, f ++ List.replicate v 0, v)) := fun v _ hv => by
      unfold zero; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      refine (then_ok (readBits_eq (by omega))).trans ?_
      rw [hv]; exact then_ok (fill v y f)
    rw [List.range'_succ, List.forIn_cons]
    by_cases c : z < 3
    · rw [repeats_few c] at h hp ⊢
      have := has_low.1 h
      rw [step z (by omega) (by omega)]
      exact ⟨z, by omega, by rw [low_length]; exact zero_last (by omega)⟩
    · obtain ⟨w, rfl⟩ : ∃ w, z = w + 3 := ⟨z - 3, by omega⟩
      rw [repeats_three] at h hp hn ⊢
      rw [List.length_append, low_length] at hp hn ⊢
      obtain ⟨h1, h2⟩ := has_append.1 h
      have := has_low.1 h1
      rw [step 3 (by omega) (by omega)]
      obtain ⟨r, r1, r2⟩ := zeros_eq w n (i + 1) (p + 2) (y + 3) (f ++ List.replicate 3 0) (by simpa using h2) (by omega) (by omega)
      refine ⟨r, r1, r2.trans ?_⟩
      rw [List.append_assoc, List.replicate_append_replicate, Nat.add_comm 3 w, Nat.add_assoc, Nat.add_assoc, Nat.add_comm 3 w]

abbrev Reading := ForwardBits × Int × Nat × List Int
def count (s : Reading) : DecodeResult (ForInStep Reading) := do
  let x ← Fse.readProbability s.1 s.2.1.toNat
  if (x.1 == 0) = true then do
    let t ← forIn (List.range' 0 [:x.2.totalBits + 1].size) (x.2, s.2.2.1 + 1, s.2.2.2 ++ [x.1], 3) zero
    if (t.2.2.2 == 3) = true then do
      throw DecodeError.impossible
      pure (.yield (t.1, s.2.1 - x.1.natAbs, t.2.1, t.2.2.1))
    else pure (.yield (t.1, s.2.1 - x.1.natAbs, t.2.1, t.2.2.1))
  else pure (.yield (x.2, s.2.1 - x.1.natAbs, s.2.2.1 + 1, s.2.2.2 ++ [x.1]))
/-- One turn of the loop that reads the probabilities. -/
def turn (m _i : Nat) (s : Reading) : DecodeResult (ForInStep Reading) := if s.2.1 > 0 then if s.2.2.1 > m then do
      throw DecodeError.symbolOutOfRange
      count s
    else count s
  else pure (.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))

/-- Between two turns: `f` is read, and the rest is there. -/
def Halfway (b : ByteArray) (k : StreamKind) (m e : Nat) (c : List Int) (j : Nat) (s : Reading) : Prop := ∃ (p most : Nat) (c' : List Int), 1 ≤ most ∧ s.1 = ⟨b, p, k⟩ ∧ s.2.1 = (most : Int) - 1 ∧ s.2.2.1 = s.2.2.2.length ∧
  s.2.2.2 ++ c' = c ∧ Rest (Huff.stream (nums b)) most p c' e ∧ (c' = [] ∨ j + c'.length ≤ m + 1)

theorem turn_ok {m e j i : Nat} {c : List Int} {s : Reading} (he : e ≤ 8 * b.size) (hc : c.length ≤ m + 1) (h : Halfway b k m e c j s) : ∃ s', turn m i s = .ok (.yield s') ∧ Halfway b k m e c (j + 1) s' := by
  obtain ⟨p, most, c', h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨r, rem, y, f⟩ := s
  simp only at h2 h3 h4 h5; subst h2 h3 h4
  by_cases c1 : most = 1
  · subst c1
    have := (Rest.done.1 h6).1
    exact ⟨_, by unfold turn; simp only; rw [ite_eq_right (by omega)]; rfl, p, 1, c', h1, rfl, rfl, rfl, h5, h6, .inl this⟩
  have c1 : 1 < most := by omega
  have ne := h6.ne c1
  have h7 := h7.resolve_left ne
  have fl : f.length + c'.length ≤ m + 1 := by rw [← List.length_append, h5]; exact hc
  have pos : 0 < c'.length := List.length_pos_iff.2 ne
  have en : ∀ x, turn m i ((⟨b, p, k⟩ : ForwardBits), (most : Int) - 1, f.length, f) = x ↔ count ((⟨b, p, k⟩ : ForwardBits), (most : Int) - 1, f.length, f) = x := fun x => by
    unfold turn; simp only; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  obtain ⟨bs, nb, has, rfl⟩ := h6
  have tn : ((most : Int) - 1).toNat = most - 1 := by omega
  -- One number, and what it is.
  have num : ∀ v rest, v ≤ most → bs = number most v ++ rest → Fse.readProbability ⟨b, p, k⟩ (most - 1) = .ok ((v : Int) - 1, ⟨b, p + (number most v).length, k⟩) ∧ Has N (p + (number most v).length) rest := fun v rest hv e => by
    rw [e] at has he; obtain ⟨a1, a2⟩ := has_append.1 has
    obtain ⟨x1, x2⟩ := (has_number h1 hv).1 a1
    rw [List.length_append] at he
    exact ⟨by rw [prob_eq c1 _ rfl (by rw [x2]; omega), x1, x2], a2⟩
  cases nb with
  | done => omega
  | @count _ q c'' bs' _ q0 q1 q2 nb' =>
    obtain ⟨r1, r2⟩ := num _ _ (by omega) rfl
    have vq : (((q + 1).toNat : Nat) : Int) - 1 = q := by omega
    rw [vq] at r1
    refine ⟨(⟨b, p + (number most (q + 1).toNat).length, k⟩, (most : Int) - 1 - q.natAbs, f.length + 1, f ++ [q]), (en _).2 ?_, p + (number most (q + 1).toNat).length, most - cells q, c'', ?_, rfl, ?_, ?_, ?_, ⟨bs', nb', r2, by rw [List.length_append]; omega⟩, .inr (by simp only [List.length_cons] at h7; omega)⟩
    · unfold count; simp only [tn]
      refine (then_ok r1).trans ?_
      rw [ite_eq_right (by simpa using q0)]; rfl
    · unfold cells; split <;> omega
    · simp only; unfold cells; split <;> omega
    · simp
    · simpa using h5
  | @zeros _ z c'' bs' _ nb' =>
    obtain ⟨r1, r2⟩ := num 1 _ (by omega) rfl
    obtain ⟨r3, r4⟩ := has_append.1 r2
    simp only [List.length_append] at he
    obtain ⟨r, r5, r6⟩ := zeros_eq (k := k) z (8 * b.size + 1) 0 _ (f.length + 1) (f ++ [((1 : Nat) : Int) - 1]) r3 (by omega) (by omega)
    refine ⟨(⟨b, p + (number most 1).length + (repeats z).length, k⟩, (most : Int) - 1 - (((1 : Nat) : Int) - 1).natAbs, f.length + 1 + z, f ++ [((1 : Nat) : Int) - 1] ++ List.replicate z 0), (en _).2 ?_, p + (number most 1).length + (repeats z).length, most, c'', h1, rfl, ?_, ?_, ?_, ⟨bs', nb', r4, by simp only [List.length_append]; omega⟩, .inr (by simp only [List.length_cons, List.length_append, List.length_replicate] at h7; omega)⟩
    · unfold count; simp only [tn]
      refine (then_ok r1).trans ?_
      rw [ite_eq_left (by simp)]
      have sz : [:(⟨b, p + (number most 1).length, k⟩ : ForwardBits).totalBits + 1].size = 8 * b.size + 1 := by simp [Std.Legacy.Range.size, ForwardBits.totalBits, Nat.mul_comm]
      simp only [sz]
      refine (then_ok r6).trans ?_
      rw [ite_eq_right (by simpa using r5)]; rfl
    · simp only; omega
    · simp only [List.length_append, List.length_singleton, List.length_replicate]
    · simpa using h5

/-- **Upstream reads the description of a table as we say it is written**, and makes the table. -/
theorem describe {L used top m : Nat} {c : List Int} (h : Probabilities (nums b) L c used) (hL : L ≤ top) (hc : c.length ≤ m + 1) (two : 2 ≤ (c.filter (· ≠ 0)).length) :
    ∃ r, Fse.decodeTable ⟨b, 0, k⟩ top m = .ok (table L c, r) ∧ r.bytesConsumed = used ∧ used ≤ b.size := by
  obtain ⟨h5, lo, e, re, he, hu⟩ := (probabilities_iff (k := 0) (nums_lt b) (Nat.zero_le _)).1 h
  rw [nums_length] at he
  have ge : 4 ≤ e := by obtain ⟨_, _, _, x⟩ := re; omega
  have v : Valid L c := by
    obtain ⟨bs, nb, -, -⟩ := re
    obtain ⟨s1, s2⟩ := nb.sum
    exact ⟨h5, s2, by omega⟩
  have rb : (⟨b, 0, k⟩ : ForwardBits).readBits 4 = .ok (L - 5, ⟨b, 0 + 4, k⟩) := by
    rw [readBits_eq (by omega)]; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at lo ⊢; rw [← lo]
  have eL : L - 5 + 5 = L := by omega
  obtain ⟨s, f1, p, most, c', g1, g2, g3, g4, g5, g6, g7⟩ := forIn_ok (f := turn m) (Halfway b k m e c) (List.range' 0 (m + 2)) 0 (⟨b, 0 + 4, k⟩, (2 : Int) ^ L, 0, []) (fun j _ s hs => turn_ok he hc hs)
    ⟨4, 2 ^ L + 1, c, Nat.le_add_left .., rfl, by simp only; rw [Int.natCast_add, Int.natCast_pow]; exact (Int.add_sub_cancel ..).symm, rfl, rfl, by simpa using re, .inr (by omega)⟩
  have ce : c' = [] := g7.resolve_right (by simp only [List.length_range']; omega)
  subst ce
  have m1 : most = 1 := by
    rcases Nat.lt_or_ge 1 most with q | q
    · exact absurd rfl (g6.ne q)
    · omega
  subst m1
  have pe := (Rest.done.1 g6).2
  rw [List.append_nil] at g5
  refine ⟨s.1, ?_, by rw [g2, hu]; simp only [ForwardBits.bytesConsumed]; omega, by rw [hu]; omega⟩
  unfold Fse.decodeTable
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (then_ok rb).trans ?_
  simp only [eL]
  rw [ite_eq_right (by omega)]
  have sz : [:m + 2].size = m + 2 := by simp [Std.Legacy.Range.size]
  simp only [sz]
  refine (then_ok f1).trans ?_
  rw [ite_eq_right (by rw [g3]; omega)]
  refine (then_ok (by rw [g5]; exact build v two)).trans ?_
  rfl
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Written

/-- What is left behind a cursor. -/
def left (c : Cursor) : List Nat := (nums c.bytes).drop c.pos
theorem remaining_eq (c : Cursor) : c.remaining = (left c).length := by rw [left, List.length_drop, nums_length]; rfl
theorem nums_extract (b : ByteArray) (i j : Nat) : nums (b.extract i j) = ((nums b).drop i).take (j - i) := by
  unfold nums; rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]
theorem rest_eq (c : Cursor) : nums c.rest = left c := by
  rw [Cursor.rest, nums_extract, left]; exact List.take_of_length_le (by rw [List.length_drop, nums_length]; exact Nat.le_refl _)

variable {c : Cursor}
theorem readByte_ok {v : Nat} {t : List Nat} (h : left c = v :: t) : ∃ x : UInt8, x.toNat = v ∧ c.readByte = .ok (x, { c with pos := c.pos + 1 }) ∧ left { c with pos := c.pos + 1 } = t := by
  have l : c.pos < (nums c.bytes).length := by
    have := congrArg List.length h; rw [left, List.length_drop, List.length_cons] at this; omega
  unfold left at h ⊢; rw [List.drop_eq_getElem_cons l] at h; injection h with h1 h2
  have g := nums_get c.bytes c.pos
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some, h1] at g
  unfold Cursor.readByte
  cases e : c.bytes[c.pos]? with
  | none => rw [nums_length] at l; rw [getElem?_pos c.bytes c.pos l] at e; cases e
  | some x => rw [e] at g; exact ⟨x, g.symm, rfl, h2⟩
theorem readBytes_ok {n : Nat} {a t : List Nat} (h : left c = a ++ t) (hn : a.length = n) : ∃ x, nums x = a ∧ c.readBytes n = .ok (x, { c with pos := c.pos + n }) ∧ left { c with pos := c.pos + n } = t := by
  unfold Cursor.readBytes
  rw [ite_eq_right (by rw [remaining_eq, h, List.length_append]; omega)]
  refine ⟨_, ?_, rfl, ?_⟩
  · rw [nums_extract, show c.pos + n - c.pos = n by omega, show (nums c.bytes).drop c.pos = _ from h, ← hn, List.take_left]
  · unfold left at h ⊢; simp only; rw [← List.drop_drop, h, ← hn, List.drop_left]
theorem skip_ok {n : Nat} (h : n ≤ (left c).length) : c.skip n = .ok { c with pos := c.pos + n } ∧ left { c with pos := c.pos + n } = (left c).drop n := by
  unfold Cursor.skip; rw [ite_eq_right (by rw [remaining_eq]; omega)]
  exact ⟨rfl, by unfold left; simp only; rw [List.drop_drop]⟩

theorem fold_le : ∀ (l : List UInt8), l.reverse.foldl (fun v b => v * 256 + b.toNat) 0 = Huff.stream (l.map (·.toNat))
  | [] => rfl
  | a :: l => by rw [List.reverse_cons, List.foldl_append, fold_le l, List.map_cons, Huff.stream, List.foldl_cons, List.foldl_nil]; omega
theorem stream_le : ∀ (n v : Nat), v < 256 ^ n → Huff.stream (le n v) = v
  | 0, v, h => by simp only [Nat.pow_zero] at h; simp only [le, Huff.stream]; omega
  | n + 1, v, h => by rw [Nat.pow_succ] at h; rw [le, Huff.stream, stream_le n _ (by omega)]; omega
theorem readLE_ok {n v : Nat} {t : List Nat} (h : left c = le n v ++ t) (hv : v < 256 ^ n) : c.readUIntLE n = .ok (v, { c with pos := c.pos + n }) ∧ left { c with pos := c.pos + n } = t := by
  obtain ⟨x, h1, h2, h3⟩ := readBytes_ok h (le_length n v)
  refine ⟨?_, h3⟩
  unfold Cursor.readUIntLE; rw [h2]; simp only
  rw [← Array.foldl_toList, Array.toList_reverse, fold_le, show x.data.toList.map _ = _ from h1, stream_le n v hv]
theorem field_eq (v o n : Nat) : bitField v o n = v / 2 ^ o % 2 ^ n := by
  unfold bitField; rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Huff

abbrev Slots := Array Huffman.Entry
def fillSlot (base : Nat) (e : Huffman.Entry) (offset : Nat) (a : Slots) : DecodeResult (ForInStep Slots) := do
  let x ← a.setOrImpossible (base + offset) e
  pure (.yield x)
theorem slots_ok (a : Slots) (e : Huffman.Entry) (base n : Nat) (h : base + n ≤ a.size) :
    ∃ a', forIn (List.range' 0 n) a (fillSlot base e) = .ok a' ∧ a'.size = a.size ∧ ∀ i, a'[i]? = if base ≤ i ∧ i < base + n then some e else a[i]? := by
  obtain ⟨a', h1, h2⟩ := forIn_ok (f := fillSlot base e) (fun j (s : Slots) => s.size = a.size ∧ ∀ i, s[i]? = if base ≤ i ∧ i < base + j then some e else a[i]?) (List.range' 0 n) 0 a
    (fun j hj s ⟨s1, s2⟩ => by
      simp only [List.length_range', Nat.zero_add] at hj s1 s2 ⊢
      refine ⟨_, by unfold fillSlot; simp only [List.getElem_range', Nat.zero_add, Nat.one_mul]; rw [set_ok _ _ (by omega)]; rfl, by simpa using s1, fun i => ?_⟩
      by_cases q : base + j = i
      · subst q; rw [Array.getElem?_set_self, ite_eq_left (by omega)]
      · rw [Array.getElem?_set_ne _ q, s2]
        by_cases r : base ≤ i ∧ i < base + j
        · rw [ite_eq_left r, ite_eq_left (by omega)]
        · rw [ite_eq_right r, ite_eq_right (by omega)])
    ⟨rfl, fun i => by rw [ite_eq_right (by omega)]⟩
  rw [List.length_range', Nat.zero_add] at h2
  exact ⟨a', h1, h2⟩

/-- All symbols of lower weights than `w` have their entries, and those of weight `w` below `n`. -/
structure Filled (L : Nat) (ws : List Nat) (w n : Nat) (s : Slots × Nat) : Prop where
  next : s.2 = acc (cnt ws) (w - 1) + cnt (ws.take n) w * 2 ^ (w - 1)
  size : s.1.size = 2 ^ L
  done : ∀ k, k < ws.length → ws.getD k 0 ≠ 0 → (ws.getD k 0 < w ∨ ws.getD k 0 = w ∧ k < n) → first ws k + 2 ^ (ws.getD k 0 - 1) ≤ s.2 ∧
    ∀ t, t < 2 ^ (ws.getD k 0 - 1) → s.1[first ws k + t]? = some ⟨k, L + 1 - ws.getD k 0⟩
  all : ∀ i, i < s.2 → ∃ e, s.1[i]? = some e ∧ e.symbol < ws.length ∧ 1 ≤ e.numBits ∧ e.numBits ≤ L

def symbolStep (L w : Nat) (x : Nat × Nat) (s : Slots × Nat) : DecodeResult (ForInStep (Slots × Nat)) := if (x.2 == L + 1 - w) = true then
    if s.2 + 2 ^ (L - (L + 1 - w)) > s.1.size then do
      throw DecodeError.incompleteCode
      let a ← forIn (List.range' 0 [:2 ^ (L - (L + 1 - w))].size) s.1 (fillSlot s.2 ⟨x.1, L + 1 - w⟩)
      pure (.yield (a, s.2 + 2 ^ (L - (L + 1 - w))))
    else do
      let a ← forIn (List.range' 0 [:2 ^ (L - (L + 1 - w))].size) s.1 (fillSlot s.2 ⟨x.1, L + 1 - w⟩)
      pure (.yield (a, s.2 + 2 ^ (L - (L + 1 - w))))
  else pure (.yield (s.1, s.2))
def lengths (L : Nat) (ws : List Nat) : List (Nat × Nat) := ws.zipIdx.map fun x => (x.2, if (x.1 == 0) = true then 0 else L + 1 - x.1)

variable {L : Nat} {ws : List Nat}
theorem getD_of {k : Nat} (h : k < ws.length) : ws.getD k 0 = ws[k] := by simp [List.getD_eq_getElem?_getD, h]
theorem Filled.step (W : Whole L ws) {w n : Nat} (hw : 1 ≤ w ∧ w ≤ L) (hn : n < ws.length) {s : Slots × Nat} (F : Filled L ws w n s) :
    ∃ s', symbolStep L w (n, if (ws[n] == 0) = true then 0 else L + 1 - ws[n]) s = .ok (.yield s') ∧ Filled L ws w (n + 1) s' := by
  have wl := W.low ws[n] (List.getElem_mem hn)
  have ct := cnt_take (r := w) hn
  rw [getD_of hn] at ct
  have c1 : ((if (ws[n] == 0) = true then 0 else L + 1 - ws[n]) == L + 1 - w) = decide (ws[n] = w) := by
    by_cases z : ws[n] = 0
    · simp only [z]; rw [decide_eq_false (by omega)]; simp; omega
    · rw [ite_eq_right (by simpa using z)]
      by_cases q : ws[n] = w
      · simp [q]
      · rw [decide_eq_false q]; simp only [beq_eq_false_iff_ne]; omega
  unfold symbolStep; simp only [c1, decide_eq_true_eq]
  by_cases q : ws[n] = w
  · rw [ite_eq_left q]
    rw [ite_eq_left q.symm] at ct
    have fn : first ws n = s.2 := by unfold first; rw [getD_of hn, q, F.next]
    have ex : L - (L + 1 - w) = w - 1 := by omega
    have lt := cnt_take_lt hn; rw [getD_of hn, q] at lt
    have rm : s.2 + 2 ^ (w - 1) ≤ 2 ^ L := by
      have a := acc_mono (R := cnt ws) hw.2
      obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
      rw [W.sum, acc] at a
      have b := Nat.mul_le_mul_right (2 ^ m) lt
      rw [Nat.succ_mul] at b
      have := F.next; simp only [Nat.add_sub_cancel] at this ⊢; omega
    have sz : [:2 ^ (L - (L + 1 - w))].size = 2 ^ (w - 1) := by simp [Std.Legacy.Range.size, ex]
    have Fz := F.size
    rw [ite_eq_right (by rw [ex]; omega), sz, ex]
    obtain ⟨a, a1, a2, a3⟩ := slots_ok s.1 ⟨n, L + 1 - w⟩ s.2 (2 ^ (w - 1)) (by omega)
    refine ⟨(a, s.2 + 2 ^ (w - 1)), then_ok a1, ?_, a2.trans F.size, fun k hk hz hc => ?_, fun i hi => ?_⟩
    · simp only; rw [ct, F.next, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · by_cases kn : k = n
      · subst kn
        rw [fn, getD_of hn, q]
        exact ⟨Nat.le_refl _, fun t ht => by simp only; rw [a3, ite_eq_left (by omega)]⟩
      · obtain ⟨d1, d2⟩ := F.done k hk hz (by omega)
        exact ⟨by simp only; omega, fun t ht => by simp only; rw [a3, ite_eq_right (by omega)]; exact d2 t ht⟩
    · simp only at hi ⊢; rw [a3]
      by_cases r : s.2 ≤ i ∧ i < s.2 + 2 ^ (w - 1)
      · rw [ite_eq_left r]; exact ⟨_, rfl, hn, by simp only; omega, by simp only; omega⟩
      · rw [ite_eq_right r]; exact F.all i (by omega)
  · rw [ite_eq_right q]
    rw [ite_eq_right (Ne.symm q)] at ct
    exact ⟨s, rfl, by rw [ct]; exact F.next, F.size, fun k hk hz hc => F.done k hk hz (by
      rcases hc with hc | ⟨hc, hc'⟩
      · exact .inl hc
      · have : k ≠ n := fun e => q (by subst e; rw [← getD_of hn]; exact hc)
        exact .inr ⟨hc, by omega⟩), F.all⟩

/-- One entry of upstream's as a number: the length of the code, and the symbol above. -/
def entryOf (t : Huffman.Table) (i : Nat) : Nat := match t.entries[i]? with | some e => e.numBits + 256 * e.symbol | none => 0
theorem entryOf_some {t : Huffman.Table} {i : Nat} {e : Huffman.Entry} (h : t.entries[i]? = some e) : entryOf t i = e.numBits + 256 * e.symbol := by unfold entryOf; rw [h]
/-- Upstream's table is the one for these lengths of codes. -/
structure Like (t : Huffman.Table) (lens : List Nat) (L : Nat) : Prop where
  log : t.maxNumBits = L ∧ L ≤ 11
  size : t.entries.size = 2 ^ L
  good : ∀ i, i < 2 ^ L → ∃ e, t.entries[i]? = some e ∧ e.symbol < 256 ∧ 1 ≤ e.numBits ∧ e.numBits ≤ L
  reads : Written.Reads ⟨L, entryOf t⟩ lens L

theorem sums : ∀ (l : List Nat) (k : Nat), (∀ w ∈ l, w ≤ 12) → ∃ s, forIn (m := DecodeResult) l k (fun w s => if w > 11 + 1 then do
        throw DecodeError.weightTooLarge
        if (w != 0) = true then pure (.yield (s + 2 ^ (w - 1))) else pure (.yield s)
      else if (w != 0) = true then pure (.yield (s + 2 ^ (w - 1))) else pure (.yield s)) = .ok s ∧ s = k + acc (cnt l) 15
  | [], k, _ => ⟨k, rfl, by have : ∀ n, acc (cnt []) n = 0 := fun n => by induction n with | zero => rfl | succ n ih => simp [acc, ih]
                            rw [this]; rfl⟩
  | w :: l, k, h => by
    have hw := h w (List.mem_cons_self ..)
    obtain ⟨s, s1, s2⟩ := sums l (if w = 0 then k else k + 2 ^ (w - 1)) fun w h' => h w (List.mem_cons_of_mem _ h')
    refine ⟨s, ?_, ?_⟩
    · rw [List.forIn_cons, ite_eq_right (by omega)]
      by_cases z : w = 0
      · subst z; exact s1
      · rw [ite_eq_right z] at s1; rw [ite_eq_left (by simpa using z)]; exact s1
    · rw [s2]
      by_cases z : w = 0
      · subst z; rw [ite_eq_left rfl]
        have : ∀ n, acc (cnt (0 :: l)) n = acc (cnt l) n := fun n => by induction n with | zero => rfl | succ n ih => rw [acc, acc, ih]; simp [cnt]
        rw [this]
      · rw [ite_eq_right z, acc_one (R := cnt l) (Q := cnt (w :: l)) (lw := w) (fun r => by simp only [cnt, List.count_cons, beq_iff_eq]; simp only [eq_comm]) (by omega) (by omega)]; omega

theorem most_of : ∀ (l : List (Nat × Nat)) (k : Nat), (∀ x ∈ l, x.2 ≤ L) → k ≤ L → (k = L ∨ ∃ x ∈ l, x.2 = L) → forIn (m := DecodeResult) l k (fun x s => pure (.yield (max s x.2))) = .ok L
  | [], k, _, _, h => by rcases h with rfl | ⟨_, h, _⟩; · rfl
                         · cases h
  | x :: l, k, h, hk, g => by
    rw [List.forIn_cons]
    have hx := h x (List.mem_cons_self ..)
    refine most_of l (max k x.2) (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by omega) ?_
    rcases g with rfl | ⟨y, hy, e⟩
    · exact .inl (by omega)
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl (by omega)
      · exact .inr ⟨y, hy, e⟩

/-- **Upstream makes the same Huffman table** from the weights. -/
theorem huffman (W : Whole L ws) (C : Codes ws) (h256 : ws.length ≤ 256) : ∃ t, Huffman.buildFromWeights ws.dropLast 11 = .ok t ∧ Like t (ws.map (Written.length L)) L := by
  have ne : ws ≠ [] := fun e => by subst e; obtain ⟨_, _, h, _⟩ := C; cases h
  have sp : ws.dropLast ++ [ws.getLast ne] = ws := List.dropLast_concat_getLast ne
  generalize ws.getLast ne = x at sp
  generalize ws.dropLast = wd at sp ⊢
  have C' := C; rw [← sp] at C'
  obtain ⟨l1, l2, l3, l4⟩ := C'.log rfl
  obtain ⟨L', _, _, x1, x2, le, su, two, _⟩ := C'.sum
  have one : 1 ∈ ws := by obtain ⟨_, _, h, _⟩ := C; exact h
  have wl := W.log
  -- Only one log fits.
  have eL : (acc (cnt wd) 15).log2 + 1 = L := by
    have e : acc (cnt ws) 15 = 2 ^ L := by rw [← W.sum]; exact acc_zero (by omega) fun r h _ => List.count_eq_zero.2 fun q => by have := W.low r q; omega
    rw [← sp, acc_one (R := cnt wd) (lw := x) (fun r => by rw [cnt_append, cnt_one]) x1 (by have := le; omega)] at e
    have : 2 ^ L' = 2 ^ L := by rw [← su, e]
    have : L' = L := (Nat.pow_right_inj (by decide)).1 this
    subst this
    have p : 2 ^ (x - 1) ≤ 2 ^ (L' - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have p0 := Nat.two_pow_pos (x - 1)
    have p2 : 2 ^ L' = 2 * 2 ^ (L' - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have := (Nat.log2_eq_iff l1 (k := L' - 1)).2 ⟨by omega, by rw [show L' - 1 + 1 = L' by omega]; omega⟩
    omega
  obtain ⟨T, t1, t2⟩ := sums wd 0 fun w hw => Nat.le_succ_of_le (le w hw)
  rw [Nat.zero_add] at t2
  rw [← t2] at l1 l3 l4 eL
  have hL : Fse.highestBit T + 1 = L := eL
  rw [eL] at l3 l4
  have hx : Fse.highestBit (2 ^ L - T) + 1 = x := l3.symm
  have low2 : (2 ^ L - T &&& 2 ^ L - T - 1) = 0 := by rw [← l4, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  have lp := Nat.two_pow_pos (2 ^ L - T).log2
  have cp : 2 ≤ ws.countP (fun x => x != 0) := by
    rw [sp] at two
    refine Nat.le_trans two ?_
    rw [cnt, List.count_eq_countP]; exact List.countP_mono_left fun a _ h => by simp only [beq_iff_eq] at h; subst h; rfl
  have mx : forIn (m := DecodeResult) (lengths L ws) 0 (fun x s => pure (.yield (max s x.2))) = .ok L := by
    refine most_of _ 0 (fun y hy => ?_) (Nat.zero_le _) (.inr ?_)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; simp only; split
      · exact Nat.zero_le _
      · rename_i q; have : z.1 ≠ 0 := by simpa using q
        omega
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem one
      exact ⟨(i, L + 1 - 1), List.mem_map.2 ⟨(1, i), List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hi, e]; simp⟩, rfl⟩, by simp⟩
  -- All weights.
  obtain ⟨s, s1, s2⟩ := forIn_ok (f := fun (w : Nat) (s : Slots × Nat) => (do
        let t ← forIn (lengths L ws) (s.1, s.2) (symbolStep L w)
        pure (.yield (t.1, t.2)) : DecodeResult (ForInStep (Slots × Nat)))) (fun j s => Filled L ws (j + 1) 0 s) (List.range' 1 L) 0 (Array.replicate (2 ^ L) ⟨0, 0⟩, 0)
    (fun j hj s F => by
      simp only [List.length_range', Nat.zero_add, List.getElem_range', Nat.one_mul] at hj F ⊢
      obtain ⟨s', a1, a2⟩ := forIn_ok (f := symbolStep L (1 + j)) (fun n s => Filled L ws (1 + j) n s) (lengths L ws) 0 (s.1, s.2) (fun n hn s F => by
        have hn : n < ws.length := by simpa [lengths] using hn
        simp only [Nat.zero_add] at F ⊢
        obtain ⟨s', b1, b2⟩ := F.step W (by omega) hn
        exact ⟨s', by simpa [lengths] using b1, b2⟩) (by rw [Nat.add_comm]; exact F)
      refine ⟨s', then_ok a1, ?_⟩
      have ll : (lengths L ws).length = ws.length := by simp [lengths]
      rw [ll, Nat.zero_add] at a2
      refine ⟨?_, a2.size, fun k hk hz hc => a2.done k hk hz (by omega), a2.all⟩
      have := a2.next
      rw [List.take_length, show 1 + j - 1 = j by omega, Nat.add_comm 1 j] at this
      rw [this, show j + 1 + 1 - 1 = j + 1 by omega, acc]; simp)
    ⟨by simp [acc], by simp, fun k _ hz hc => by omega, fun i hi => by simp at hi⟩
  rw [List.length_range', Nat.zero_add] at s2
  have sn : s.2 = 2 ^ L := by rw [s2.next, Nat.add_sub_cancel, W.sum]; simp
  have ss := s2.size
  refine ⟨⟨L, s.1⟩, ?_, ⟨rfl, wl.2⟩, ss, fun i hi => ?_, rfl, ?_⟩
  · unfold Huffman.buildFromWeights
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    refine (then_ok t1).trans ?_
    rw [ite_eq_right (by simpa using l1)]
    simp only [hL, hx, sp]
    rw [ite_eq_right (by rw [low2]; simp; omega), ite_eq_right (by omega), ite_eq_right (by simpa using one)]
    refine (then_ok mx).trans ?_
    rw [ite_eq_right (by omega)]
    have sz : [1:L + 1].size = L := by simp [Std.Legacy.Range.size]
    rw [sz]
    refine (then_ok s1).trans ?_
    rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq, Decidable.not_not]; omega)]; rfl
  · obtain ⟨e, e1, e2, e3⟩ := s2.all i (by omega)
    exact ⟨e, e1, by omega, e3⟩
  · rw [Written.weights_back W.low]
    intro k hk hz t ht
    have := (s2.done k hk hz (.inl (by have := W.low _ (List.getElem_mem hk); rw [getD_of hk]; omega))).2 t ht
    simp only [entryOf, this]
end Zstd.Upstream
