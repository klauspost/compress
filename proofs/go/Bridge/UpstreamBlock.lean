import Bridge.UpstreamTables
import Bridge.ExeFacts
import Bridge.PartFacts
import Bridge.StreamFacts
/-! Upstream reads the two sections of a block that `TCB/Block.lean` allows an encoder to write: the literals, and the sequences with what they make. -/
namespace Zstd.Upstream
open Zstd.Bits Zstd.Written Zstd.Seq Zstd.Dec

/-- A table that a decoder keeps, as one of upstream's. -/
def kept : Kept → Fse.Table | .rle k => .rle k | .fse L c => table L c
def symbolType : Part → Sequences.SymbolType | .ll => Sequences.literalLengthSymbolType | .ml => Sequences.matchLengthSymbolType | .off => Sequences.offsetSymbolType
def tableOf (t : Sequences.Tables) : Part → Fse.Table | .ll => t.literalLength | .ml => t.matchLength | .off => t.offset
/-- Upstream has the tables that our decoder has. It may have more. -/
def Has (k : Part → Option Kept) (t : Option Sequences.Tables) : Prop := ∀ p K, k p = some K → ∃ t', t = some t' ∧ tableOf t' p = kept K

theorem entry_eq {L u : Nat} {c : List Int} (h : u < 2 ^ L) : (table L c).entry u = .ok ⟨(Fse.cell L c u).sym, (Fse.cell L c u).bits, (Fse.cell L c u).base⟩ := by
  unfold table Fse.Table.entry; simp [h]
theorem alike {p : Part} {K : Kept} {T : Nat → Cell} (g : K.Good) (h : ∀ u, u < 2 ^ K.log → K.cell p u = some (T u)) : Alike p (kept K) K.log T := by
  refine ⟨by cases K <;> rfl, fun u hu => ?_⟩
  have n := cell_next g hu (h u hu)
  have h := h u hu
  cases K with
  | rle k => simp only [Kept.cell] at h; obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.1 h; exact ⟨⟨k, 0, 0⟩, rfl, by rw [← h], by rw [← h], n, by rw [hr, ← h]⟩
  | fse L c => simp only [Kept.cell] at h; obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, entry_eq hu, by rw [← h], by rw [← h], n, by rw [← h]; exact hr⟩

theorem predefined_eq : ∀ p, (symbolType p).predefined = kept (.fse (default' p).1 (default' p).2)
  | .ll => by unfold symbolType Sequences.literalLengthSymbolType Fse.literalLengthPredefined Fse.predefinedTable; simp only; rw [show Fse.buildTable Fse.literalLengthFreqs 6 = _ from build (default_valid .ll) (by decide)]; rfl
  | .ml => by unfold symbolType Sequences.matchLengthSymbolType Fse.matchLengthPredefined Fse.predefinedTable; simp only; rw [show Fse.buildTable Fse.matchLengthFreqs 6 = _ from build (default_valid .ml) (by decide)]; rfl
  | .off => by unfold symbolType Sequences.offsetSymbolType Fse.offsetPredefined Fse.predefinedTable; simp only; rw [show Fse.buildTable Fse.offsetFreqs 5 = _ from build (default_valid .off) (by decide)]; rfl
theorem codes_le : ∀ p, codes p ≤ (symbolType p).maxSymbol + 1 := fun p => by cases p <;> decide

/-- One table, by its mode. -/
theorem resolve_ok {p : Part} {old : Option Kept} {m : Nat} {bs t : List Nat} {K : Kept} {c : Cursor} {prev : Option Fse.Table} (d : Described p old m bs K) (h : left c = bs ++ t)
    (o : ∀ K, old = some K → prev = some (kept K)) : ∃ c', Sequences.resolveTable (.ofNat m) (symbolType p) prev c = .ok (kept K, c') ∧ left c' = t := by
  cases d with
  | predefined => exact ⟨c, by rw [← predefined_eq]; rfl, h⟩
  | @rle k hk =>
    obtain ⟨x, h1, h2, h3⟩ := readByte_ok h
    refine ⟨_, ?_, h3⟩
    refine (then_ok h2).trans ?_
    have := codes_le p
    simp only [h1]; rw [ite_eq_right (by omega)]; rfl
  | @fse L cs bytes hL hl two v P =>
    have P : Input.Probabilities (nums c.rest) L cs bs.length := by rw [rest_eq, h]; exact P.more
    obtain ⟨r, r1, r2, r3⟩ := describe (k := .sequences) (top := (symbolType p).maxAccuracyLog) (m := (symbolType p).maxSymbol) P (by revert hL; cases p <;> simp [symbolType] <;> exact id) (Nat.le_trans hl (codes_le p)) two
    obtain ⟨s1, s2⟩ := skip_ok (c := c) (n := bs.length) (by rw [h, List.length_append]; omega)
    refine ⟨_, ?_, by rw [s2, h, List.drop_left]⟩
    show Sequences.resolveTable .fseCompressed _ _ _ = _
    refine (then_ok r1).trans ?_
    simp only [r2]; refine (then_ok s1).trans ?_; rfl
  | again ho =>
    refine ⟨c, ?_, h⟩
    show Sequences.resolveTable .repeat _ _ _ = _
    rw [o _ ho]; rfl

/-- How many sequences there are. -/
def countOf (v : Nat) (c : Cursor) : DecodeResult (Nat × Cursor) := if v < 128 then pure (v, c)
  else if v < 255 then do
    let (y, c) ← c.readByte
    pure ((v - 128) * 256 + y.toNat, c)
  else do
    let (y, c) ← c.readByte
    let (z, c) ← c.readByte
    pure (y.toNat + z.toNat * 256 + 32512, c)
theorem count_ok {n : Nat} {c : Cursor} {t : List Nat} (h : left c = howMany n ++ t) : ∃ (x : UInt8) (c1 c' : Cursor), c.readByte = .ok (x, c1) ∧ countOf x.toNat c1 = .ok (n, c') ∧ left c' = t := by
  unfold howMany at h; unfold countOf
  split at h
  · rename_i q
    obtain ⟨x, h1, h2, h3⟩ := readByte_ok h
    exact ⟨x, _, _, h2, by rw [h1, ite_eq_left q]; rfl, h3⟩
  · split at h
    · rename_i q q'
      obtain ⟨x, h1, h2, h3⟩ := readByte_ok h
      obtain ⟨y, h4, h5, h6⟩ := readByte_ok h3
      refine ⟨x, _, _, h2, ?_, h6⟩
      rw [h1, ite_eq_right (by omega), ite_eq_left (by omega)]
      refine (then_ok h5).trans ?_
      simp only [h4]; rw [show (128 + n / 256 - 128) * 256 + n % 256 = n by omega]; rfl
    · rename_i q q'
      obtain ⟨x, h1, h2, h3⟩ := readByte_ok h
      obtain ⟨y, h4, h5, h6⟩ := readByte_ok h3
      obtain ⟨z, h7, h8, h9⟩ := readByte_ok h6
      refine ⟨x, _, _, h2, ?_, h9⟩
      rw [h1, ite_eq_right (by omega), ite_eq_right (by omega)]
      refine (then_ok h5).trans ((then_ok h8).trans ?_)
      simp only [h4, h7]; rw [show (n - 0x7f00) % 256 + (n - 0x7f00) / 256 * 256 + 32512 = n by omega]; rfl

theorem count_then {β : Type} (F : Nat × Cursor → DecodeResult β) (v : Nat) (c : Cursor) : (if v < 128 then (do let x ← pure (v, c); F x) else if v < 255 then (do
      let y ← c.readByte
      let x ← pure ((v - 128) * 256 + y.1.toNat, y.2)
      F x) else do
      let y ← c.readByte
      let z ← y.2.readByte
      let x ← pure (y.1.toNat + z.1.toNat * 256 + 32512, z.2)
      F x) = countOf v c >>= F := by
  unfold countOf; split
  · rfl
  · split
    · cases c.readByte <;> rfl
    · cases c.readByte with
      | error => rfl
      | ok y => simp only [bind, Except.bind]; cases y.2.readByte <;> rfl

/-! ### The numbers of a sequence are not too small -/
theorem row_min {p : Part} {k : Nat} {r : Nat × Nat} (h : row p k = some r) : match p with | .ll => True | .ml => 3 ≤ r.1 | .off => 1 ≤ r.1 := by
  cases p with
  | ll => trivial
  | off => simp only [row] at h; split at h <;> cases h; exact Nat.two_pow_pos _
  | ml =>
    have : ∀ k < 53, ∀ r, row .ml k = some r → 3 ≤ r.1 := by
      have : ∀ k < 53, (match row .ml k with | some r => decide (3 ≤ r.1) | none => true) = true := by decide
      intro k hk r hr; have := this k hk; rw [hr] at this; simpa using this
    refine this k ?_ r h
    simp only [row] at h; split at h
    · omega
    · have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
/-- For which upstream has no errors. -/
def Fair (l : List Num) : Prop := ∀ q ∈ l, 1 ≤ q.off ∧ 3 ≤ q.ml
theorem raws_fair {t : Part → Fse.Table} {log : Part → Nat} {T : Part → Nat → Seq.Cell} (h : ∀ p, Alike p (t p) (log p) (T p)) {M : Nat} : ∀ (n : Nat) (x : (Part → Seq.Cell) × Nat) {l p},
    (∀ p, ∃ u, u < 2 ^ log p ∧ x.1 p = T p u) → raws T M n x = some (l, p) → Fair l
  | 0, x, l, p, _, e => by cases e; exact fun _ h => by cases h
  | n + 1, x, l, p, hx, e => by
    rw [raws] at e
    obtain ⟨v, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e3, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have lo := fun p => (Dec.nums_lt e1 p).1
    have mi : 3 ≤ (x.1 .ml).base ∧ 1 ≤ (x.1 .off).base := by
      obtain ⟨u, hu, e⟩ := hx .ml; obtain ⟨_, _, _, _, _, r⟩ := (h .ml).cells u hu
      obtain ⟨u', hu', e'⟩ := hx .off; obtain ⟨_, _, _, _, _, r'⟩ := (h .off).cells u' hu'
      rw [e, e']; exact ⟨row_min r, row_min r'⟩
    have ih := raws_fair h n y (l := z.1) (p := z.2) (by
      split at e2
      · cases e2; exact hx
      · simp only [states, bind] at e2
        obtain ⟨a, a1, e2⟩ := Option.bind_eq_some_iff.1 e2
        obtain ⟨b, b1, e2⟩ := Option.bind_eq_some_iff.1 e2
        obtain ⟨c, c1, e2⟩ := Option.bind_eq_some_iff.1 e2
        cases e2
        have a2 := take_lt a1; have b2 := take_lt b1; have c2 := take_lt c1
        have bound : ∀ p, (x.1 p).next + 2 ^ (x.1 p).bits ≤ 2 ^ log p := fun p => by obtain ⟨u, hu, e⟩ := hx p; obtain ⟨_, _, _, _, b, _⟩ := (h p).cells u hu; rw [e]; exact b
        have := bound .ll; have := bound .ml; have := bound .off
        intro p; cases p <;> exact ⟨_, by omega, rfl⟩) e3
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨Nat.le_trans mi.2 (lo .off), Nat.le_trans mi.1 (lo .ml)⟩
    · exact ih q hq
theorem reads_fair {t : Part → Fse.Table} {log : Part → Nat} {T : Part → Nat → Seq.Cell} (h : ∀ p, Alike p (t p) (log p) (T p)) {inn : List Nat} {n : Nat} {l} (e : reads T log inn n = some l) : Fair l := by
  unfold reads at e; split at e
  · cases e
  obtain ⟨s, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, e2, e⟩ := Option.bind_eq_some_iff.1 e
  split at e <;> cases e
  refine raws_fair h n s (l := z.1) (p := z.2) ?_ e2
  simp only [begin', bind] at e1
  obtain ⟨a, a1, e1⟩ := Option.bind_eq_some_iff.1 e1
  obtain ⟨b, b1, e1⟩ := Option.bind_eq_some_iff.1 e1
  obtain ⟨c, c1, e1⟩ := Option.bind_eq_some_iff.1 e1
  cases e1
  intro p; cases p <;> exact ⟨_, take_lt (by assumption), rfl⟩

/-- **Upstream reads a section of sequences as ours**: the sequences that it gets mean the same for a decoder at `prev`, and it keeps the same tables. -/
theorem section_ok {l : List Num} {out : List Nat} {old new : Part → Option Kept} {t : Option Sequences.Tables} {b : ByteArray} (g : ∀ p L c, old p = some (.fse L c) → Fse.Valid L c)
    (s : Section l out old new) (hb : nums b = out) (o : Has old t) {prev r : Prev} {lits left' : Nat} {sq : List Seq} (hr : resolve l prev lits = some (sq, r, left')) :
    ∃ l' t', Sequences.decodeSequencesSection t b = .ok ((l'.map conv').toArray, t') ∧ Has new t' ∧ Fair l' ∧ resolve l' prev lits = some (sq, r, left') := by
  have start : left ⟨b, 0⟩ = out := by rw [left, hb]; rfl
  rcases s with ⟨rfl, rfl, rfl⟩ | ⟨ne, k, front, stream, ⟨mode, by', d, rfl⟩, says, rfl, rfl⟩
  · obtain ⟨x, h1, h2, h3⟩ := readByte_ok start
    refine ⟨[], t, ?_, o, (fun _ h => by cases h), hr⟩
    refine (then_ok h2).trans ?_
    simp only [h1]
    have : (Cursor.atEnd { bytes := b, pos := 0 + 1 }) = true := by simp only [Cursor.atEnd, remaining_eq]; rw [h3]; rfl
    simp only [Nat.reduceLT, ite_true, pure_bind, beq_self_eq_true, this]; rfl
  rw [List.append_assoc] at start
  obtain ⟨x, c1, c2, a1, a2, a3⟩ := count_ok start
  obtain ⟨m, b1, b2, b3⟩ := readByte_ok a3
  have mode_lt : ∀ p, mode p < 4 := fun p => described_mode (d p)
  have ml := mode_lt .ll; have mo := mode_lt .off; have mm := mode_lt .ml
  have old' : ∀ p K, old p = some K → (t.map fun t => tableOf t p) = some (kept K) := fun p K h => by obtain ⟨t', rfl, e⟩ := o p K h; rw [← e]; rfl
  have b3 := b3.trans (show (by' .ll ++ by' .off ++ by' .ml) ++ stream = by' .ll ++ (by' .off ++ (by' .ml ++ stream)) by simp only [List.append_assoc])
  obtain ⟨c3, d1, d2⟩ := resolve_ok (d .ll) b3 (old' .ll)
  obtain ⟨c4, e1, e2⟩ := resolve_ok (d .off) d2 (old' .off)
  obtain ⟨c5, f1, f2⟩ := resolve_ok (d .ml) e2 (old' .ml)
  have good : ∀ p, (k p).Good := fun p => described_good (g p) (d p)
  obtain ⟨T, T1, T2⟩ := says
  obtain ⟨s, hs⟩ := T2 prev lits sq r left' hr
  obtain ⟨l', g1, g2⟩ := reads_iff.1 ⟨s, hs⟩
  have al : ∀ p, Alike p (kept (k p)) (k p).log (T p) := fun p => alike (good p) (T1 p)
  have S := sequences_eq (log := fun p => (k p).log) (al .ll) (al .off) (al .ml) c5.rest l.length
  rw [rest_eq, f2, g1] at S
  refine ⟨l', some ⟨kept (k .ll), kept (k .off), kept (k .ml)⟩, ?_, fun p K h => ⟨_, rfl, by cases h; cases p <;> rfl⟩, reads_fair al g1, g2⟩
  have n0 : l.length ≠ 0 := fun h => ne (List.length_eq_zero_iff.1 h)
  refine (then_ok a1).trans ?_
  refine (count_then _ _ _).trans ((then_ok a2).trans ?_)
  simp only; rw [ite_eq_right (by simpa using n0)]
  refine (then_ok b2).trans ?_
  simp only [b1, field_eq]
  rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq, Decidable.not_not]; omega), show (64 * mode .ll + 16 * mode .off + 4 * mode .ml) / 2 ^ 6 % 2 ^ 2 = mode .ll by omega,
    show (64 * mode .ll + 16 * mode .off + 4 * mode .ml) / 2 ^ 4 % 2 ^ 2 = mode .off by omega, show (64 * mode .ll + 16 * mode .off + 4 * mode .ml) / 2 ^ 2 % 2 ^ 2 = mode .ml by omega]
  revert d1 e1 f1
  cases t <;> (intro d1 e1 f1; refine (then_ok d1).trans ((then_ok e1).trans ((then_ok f1).trans ?_)); simp only)
  all_goals
    revert S; cases BackwardBits.fromBytes .sequences c5.rest with
    | error e => intro S; cases S
    | ok r => intro S; exact then_ok S
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Written Zstd.Seq Zstd.Dec

/-! ### Offsets -/
def reps (r : Prev) : Execution.Reps := ⟨r.r1, r.r2, r.r3⟩
/-- **Upstream means the same offset.** -/
theorem offset_ok {v ll o : Nat} {r r' : Prev} (h1 : 1 ≤ v) (h : offset v ll r = (o, r')) (h0 : o ≠ 0) : Execution.resolveOffset (reps r) ll v = .ok (o, reps r') := by
  unfold offset at h; unfold Execution.resolveOffset
  rw [ite_eq_right (by simp; omega)]
  by_cases c : 3 < v
  · rw [ite_eq_left c] at h; cases h; rw [ite_eq_left c]; rfl
  · rw [ite_eq_right c] at h; rw [ite_eq_right c]
    by_cases z : ll = 0
    · subst z
      obtain rfl | rfl | rfl : v = 1 ∨ v = 2 ∨ v = 3 := by omega
      · cases h; rfl
      · cases h; rfl
      · cases h
        have q : ¬ ((reps r).repeatOffset1 == 0 || (reps r).repeatOffset1 - 1 == 0) = true := by simp only [reps, Bool.or_eq_true, beq_iff_eq]; omega
        exact ite_eq_right q
    · obtain rfl | rfl | rfl : v = 1 ∨ v = 2 ∨ v = 3 := by omega
      all_goals (simp only [z, ite_false] at h; cases h; simp [z, reps]; rfl)

/-! ### Copies -/
abbrev oc (l : List UInt8) : List (BitVec 8) := l.map (·.toBitVec)
/-- What upstream keeps for a block behind `all`, which has the dictionary in front, is the end of it. -/
structure Ends' (h : History) (all : List UInt8) : Prop where
  size : h.size ≤ all.length
  byte : ∀ k, 1 ≤ k → k ≤ h.size → h.byteFromEnd? k = all[all.length - k]?

theorem match_ok {h : History} {all : List UInt8} (e : Ends' h all) {out : Array UInt8} {off : Nat} (h1 : 1 ≤ off) (h2 : off ≤ h.size + out.size) :
    ∃ x, Execution.matchByte? h out off = some x ∧ (oc all ++ oc out.toList).getD ((oc all ++ oc out.toList).length - off) 0 = x.toBitVec := by
  have l : (oc all ++ oc out.toList).length = all.length + out.size := by simp
  have es := e.size
  rw [l, List.getD_eq_getElem?_getD]
  unfold Execution.matchByte?
  by_cases c : off ≤ out.size
  · rw [ite_eq_left c, getElem?_pos out _ (by omega)]
    refine ⟨_, rfl, ?_⟩
    rw [List.getElem?_append_right (by simp; omega)]
    have : all.length + out.size - off - (oc all).length = out.size - off := by simp; omega
    rw [this, List.getElem?_map, Array.getElem?_toList, getElem?_pos out _ (by omega)]; rfl
  · rw [ite_eq_right c, e.byte _ (by omega) (by omega), List.getElem?_eq_getElem (by omega)]
    refine ⟨_, rfl, ?_⟩
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some]; congr 2; omega

def grow (h : History) (off _i : Nat) (s : Array UInt8) : DecodeResult (ForInStep (Array UInt8)) := match Execution.matchByte? h s off with
  | some byte => pure (.yield (s.push byte))
  | _ => do
    throw DecodeError.impossible
    pure (.yield s)
theorem copy_ok {h : History} {all : List UInt8} (e : Ends' h all) {off : Nat} (h1 : 1 ≤ off) : ∀ (n i : Nat) (out : Array UInt8), off ≤ h.size + out.size →
    ∃ out', forIn (List.range' i n) out (grow h off) = .ok out' ∧ Seq.copy off n (oc all ++ oc out.toList) = oc all ++ oc out'.toList ∧ out'.size = out.size + n
  | 0, i, out, _ => ⟨out, rfl, rfl, rfl⟩
  | n + 1, i, out, h2 => by
    obtain ⟨x, x1, x2⟩ := match_ok e h1 h2
    obtain ⟨out', y1, y2, y3⟩ := copy_ok e h1 n (i + 1) (out.push x) (by rw [Array.size_push]; omega)
    refine ⟨out', ?_, ?_, by rw [y3, Array.size_push]; omega⟩
    · rw [List.range'_succ, List.forIn_cons, show grow h off i out = .ok (.yield (out.push x)) by unfold grow; rw [x1]; rfl]; exact y1
    · rw [Seq.copy, x2, ← y2, Array.toList_push]; simp [oc]

/-! ### All sequences of a block -/
abbrev Out := Array UInt8 × Nat × Execution.Reps
def rest (cfg : DecoderConfig) (w lim : Nat) (h : History) (lits : ByteArray) (q : Sequences.Sequence) (s : Out) : DecodeResult (ForInStep Out) := do
  let x ← Execution.resolveOffset s.2.2 q.literalLength q.offsetValue
  Execution.checkOffset cfg x.1 w (h.size + (s.1 ++ (lits.extract s.2.1 (s.2.1 + q.literalLength)).data).size) (h.decodedSize + (s.1 ++ (lits.extract s.2.1 (s.2.1 + q.literalLength)).data).size)
  if (s.1 ++ (lits.extract s.2.1 (s.2.1 + q.literalLength)).data).size + q.matchLength > lim then do
    throw DecodeError.decompressedBlockTooLarge
    let t ← forIn (List.range' 0 [:q.matchLength].size) (s.1 ++ (lits.extract s.2.1 (s.2.1 + q.literalLength)).data) (grow h x.1)
    pure (.yield (t, s.2.1 + q.literalLength, x.2))
  else do
    let t ← forIn (List.range' 0 [:q.matchLength].size) (s.1 ++ (lits.extract s.2.1 (s.2.1 + q.literalLength)).data) (grow h x.1)
    pure (.yield (t, s.2.1 + q.literalLength, x.2))
def one (cfg : DecoderConfig) (w lim : Nat) (h : History) (lits : ByteArray) (q : Sequences.Sequence) (s : Out) : DecodeResult (ForInStep Out) :=
  if s.2.1 + q.literalLength > lits.size then do
    throw DecodeError.literalsOverrun
    if s.1.size + q.literalLength > lim then do
      throw DecodeError.decompressedBlockTooLarge
      rest cfg w lim h lits q s
    else rest cfg w lim h lits q s
  else if s.1.size + q.literalLength > lim then do
      throw DecodeError.decompressedBlockTooLarge
      rest cfg w lim h lits q s
    else rest cfg w lim h lits q s

/-- The history for a block behind `made` bytes, with `dict` bytes of dictionary, that makes `n` bytes. -/
structure Behind (h : History) (all : List UInt8) (w dict made n : Nat) : Prop extends Ends' h all where
  total : all.length = dict + made
  decoded : h.decodedSize = made
  some' : h.size = all.length ∨ w ≤ h.size
  short : made + n ≤ w → n = 0 ∨ h.size = all.length

theorem exec_ok {w lim dict made n : Nat} {h : History} {all : List UInt8} (B : Behind h all w dict made n) (lits : ByteArray) (hn : n ≤ lim) : ∀ (l : List Num) (out : Array UInt8) (pos : Nat) (prev r : Prev) (sq : List Seq) (lf : Nat) (lt o : List (BitVec 8)),
    Fair l → pos ≤ lits.size → out.size + (l.map (·.ml)).sum + (lits.size - pos) = n → resolve l prev (lits.size - pos) = some (sq, r, lf) →
    exec (reach w dict (made + n)) sq (oc (lits.data.toList.drop pos)) (oc all ++ oc out.toList) = some (lt, o) →
    ∃ out' pos', forIn (l.map conv') (out, pos, reps prev) (one strictestConfig w lim h lits) = .ok (out', pos', reps r) ∧ o = oc all ++ oc out'.toList ∧ lt = oc (lits.data.toList.drop pos') ∧ pos' ≤ lits.size ∧ out'.size + (lits.size - pos') = n
  | [], out, pos, prev, r, sq, lf, lt, o, _, hp, hz, hr, he => by
    cases hr; cases he
    exact ⟨out, pos, rfl, rfl, rfl, hp, by simpa using hz⟩
  | q :: l, out, pos, prev, r, sq, lf, lt, o, fair, hp, hz, hr, he => by
    obtain ⟨f1, f2⟩ := fair q (List.mem_cons_self ..)
    simp only [resolve] at hr
    split at hr
    · cases hr
    rename_i c
    obtain ⟨⟨sq', r', lf'⟩, hu, hr⟩ := Option.map_eq_some_iff.1 hr
    cases hr
    generalize hoff : offset q.off q.ll prev = x at *
    obtain ⟨off, prev'⟩ := x
    simp only at c hu he ⊢
    rw [exec] at he; split at he
    · cases he
    rename_i d
    simp only [List.map_cons, List.sum_cons] at hz
    have ls : lits.data.toList.length = lits.size := rfl
    simp only [List.length_map, List.length_drop, List.length_append, Array.length_toList, ls] at d
    have hl : q.ll ≤ lits.size - pos := by omega
    -- The literals.
    have E : (lits.extract pos (pos + q.ll)).data.toList = (lits.data.toList.drop pos).take q.ll := by
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]; congr 1; omega
    generalize hm : out ++ (lits.extract pos (pos + q.ll)).data = mid at *
    have ml' : mid.toList = out.toList ++ (lits.data.toList.drop pos).take q.ll := by rw [← hm, Array.toList_append, E]
    have ms : mid.size = out.size + q.ll := by
      rw [← Array.length_toList, ml', List.length_append, List.length_take, List.length_drop, ls, Array.length_toList]; omega
    have bz := B.size; have bt := B.total; have bs := B.some'; have bh := B.short; have bd := B.decoded
    have near : off ≤ h.size + mid.size ∧ (off ≤ w ∨ made + mid.size < w) := by
      unfold reach at d; split at d
      · rename_i z; have := bh z; omega
      · omega
    obtain ⟨out', y1, y2, y3⟩ := copy_ok B.toEnds' (off := off) (by omega) q.ml 0 mid near.1
    have tail := exec_ok B lits hn l out' (pos + q.ll) prev' r sq' lf lt o (fun q hq => fair q (List.mem_cons_of_mem _ hq)) (by omega) (by omega)
      (by rwa [show lits.size - (pos + q.ll) = lits.size - pos - q.ll by omega]) (by
        rw [← y2, ml', ← List.drop_drop]; simpa [oc, List.map_take, List.map_drop] using he)
    obtain ⟨out2, pos2, t1, t2⟩ := tail
    refine ⟨out2, pos2, ?_, t2⟩
    rw [List.map_cons, List.forIn_cons]
    suffices st : one strictestConfig w lim h lits (conv' q) (out, pos, reps prev) = .ok (.yield (out', pos + q.ll, reps prev')) by rw [st]; exact t1
    unfold one
    rw [ite_eq_right (by simp only [conv']; omega), ite_eq_right (by simp only [conv']; omega)]
    unfold rest
    simp only [conv', hm]
    refine (then_ok (offset_ok f1 hoff (by omega))).trans ?_
    have chk : Execution.checkOffset strictestConfig off w (h.size + mid.size) (h.decodedSize + mid.size) = .ok () := by
      unfold Execution.checkOffset
      rw [ite_eq_right (by simp; omega), ite_eq_right (by omega), ite_eq_right (by simp [strictestConfig]; omega)]; rfl
    refine (then_ok chk).trans ?_
    have sz : [:q.ml].size = q.ml := by simp [Std.Legacy.Range.size]
    rw [ite_eq_right (by omega), sz]
    exact then_ok y1

theorem oct_nums (b : ByteArray) : (nums b).map (BitVec.ofNat 8) = oc b.data.toList := by
  rw [nums, List.map_map]; exact List.map_congr_left fun x _ => by simp
/-- **Upstream makes the same bytes of them.** -/
theorem makes_ok {w lim dict made : Nat} {h : History} {all : ByteArray} {org lits : ByteArray} (B : Behind h all.data.toList w dict made org.size) (hn : org.size ≤ lim) {l : List Num} (f : Fair l) {prev r : Prev}
    (M : Makes (reach w dict (made + org.size)) (nums all) prev l (nums lits) (nums org) r) :
    Execution.executeSequences strictestConfig w lim h lits (l.map conv').toArray (reps prev) = .ok (org.data, reps r) := by
  have z := M.sizes.1
  rw [nums_length, nums_length] at z
  obtain ⟨sq, lf, lt, o, m1, m2, m3⟩ := M
  simp only [oct_nums] at m2 m3
  rw [nums_length] at m1
  have ls : lits.data.toList.length = lits.size := rfl
  obtain ⟨out, pos, t1, t2, t3, t4, t5⟩ := exec_ok B lits hn l #[] 0 prev r sq lf lt o f (Nat.zero_le _) (by simp only [List.size_toArray, List.length_nil]; omega) (by simpa using m1) (by simpa using m2)
  subst t2 t3
  rw [List.append_assoc] at m3
  have m3 := List.append_cancel_left m3
  rw [← List.map_append] at m3
  have m3 : out.toList ++ lits.data.toList.drop pos = org.data.toList := (List.map_inj_right fun _ _ h => UInt8.toBitVec_inj.1 h).1 m3
  unfold Execution.executeSequences
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', ← Array.forIn_toList]
  refine (then_ok t1).trans ?_
  simp only
  rw [ite_eq_right (by omega)]
  have : out ++ (lits.extract pos lits.size).data = org.data := by
    apply Array.toList_inj.1
    rw [Array.toList_append, ← m3, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le (by rw [List.length_drop, ls]; exact Nat.le_refl _)]
  rw [this]; rfl

theorem byte_get (b : ByteArray) (i : Nat) : b[i]? = b.data.toList[i]? := by
  rw [Array.getElem?_toList]; by_cases h : i < b.size
  · rw [getElem?_pos b i h, getElem?_pos b.data i h]; rfl
  · rw [getElem?_neg b i h, getElem?_neg b.data i h]
/-- **Upstream keeps enough** of what is behind it for the next block. -/
theorem behind (dict : ByteArray) (out : Array UInt8) (w n : Nat) : Behind (History.forBlock dict out w) (dict.data.toList ++ out.toList) w dict.size out.size n := by
  have ds : dict.data.toList.length = dict.size := rfl
  have os : (ByteArray.mk out).size = out.size := rfl
  unfold History.forBlock
  by_cases c : out.size = 0 ∨ out.size < w
  · rw [ite_eq_left c]
    have sz : History.size { older := .ofByteArray dict, newer := .ofByteArray ⟨out⟩, decodedSize := out.size } = (dict.data.toList ++ out.toList).length := by
      simp only [History.size, History.View.ofByteArray, os, List.length_append, ds, Array.length_toList]
    refine ⟨⟨Nat.le_of_eq sz, fun k k1 k2 => ?_⟩, by rw [List.length_append, ds, Array.length_toList], rfl, .inl sz, fun _ => .inr sz⟩
    rw [sz, List.length_append, ds, Array.length_toList] at k2
    unfold History.byteFromEnd?
    rw [ite_eq_right (by rw [sz, List.length_append, ds, Array.length_toList]; omega), List.length_append, ds, Array.length_toList]
    simp only [History.View.ofByteArray, os, Nat.zero_add]
    split
    · rw [byte_get, List.getElem?_append_right (by omega)]; simp only; congr 1; omega
    · rw [byte_get, List.getElem?_append_left (by omega)]; congr 1; omega
  · rw [ite_eq_right c]
    have sz : History.size { older := .empty, newer := (History.View.ofByteArray ⟨out⟩).takeLast w, decodedSize := out.size } = w := by
      simp only [History.size, History.View.empty, History.View.ofByteArray, History.View.takeLast, os]; omega
    refine ⟨⟨by rw [sz, List.length_append, ds, Array.length_toList]; omega, fun k k1 k2 => ?_⟩, by rw [List.length_append, ds, Array.length_toList], rfl, .inr (Nat.le_of_eq sz.symm), fun _ => .inl (by omega)⟩
    rw [sz] at k2
    unfold History.byteFromEnd?
    rw [ite_eq_right (by rw [sz]; omega), List.length_append, ds, Array.length_toList]
    simp only [History.View.ofByteArray, History.View.takeLast, os]
    rw [ite_eq_left (by omega), byte_get, List.getElem?_append_right (by omega)]; simp only; congr 1; omega
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Input Zstd.Written
open Zstd.Fse (Cell cell Valid)

/-- Reading ahead gives what `value` says, with zeros behind the end. -/
theorem peek_value (r : BackwardBits) (n : Nat) : r.peekValue n = value n (below (Huff.stream (nums r.bytes)) r.remaining) := by
  unfold BackwardBits.peekValue; simp only [bitFieldAt_eq, Nat.shiftLeft_eq]
  rcases Nat.le_total n r.remaining with h | h
  · rw [value_below h, Nat.min_eq_left h, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  · rw [value_short h, Nat.min_eq_right h, Nat.sub_self, Nat.pow_zero, Nat.div_one]

abbrev Pass := Option (List UInt8) × Nat × Nat × BackwardBits × List UInt8
/-- Two weights in each turn, for a loop `f` that takes them like that. -/
theorem weights_loop {L : Nat} {c : List Int} {n : Nat} {f : Nat → Pass → DecodeResult (ForInStep Pass)} (v : Valid L c)
    (h1 : ∀ i a b (r : BackwardBits) out e1 e2, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → r.remaining < e1.numBits → out.length + 2 ≤ n →
      ∃ s, f i (none, a, b, r, out) = .ok (.done (some (out ++ [e1.symbol.toUInt8] ++ [e2.symbol.toUInt8]), s)))
    (h2 : ∀ i a b (r : BackwardBits) out e1 e2 e3, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → (table L c).entry (e1.baseline + r.peekValue e1.numBits) = .ok e3 →
      e1.numBits ≤ r.remaining → r.remaining - e1.numBits < e2.numBits → out.length + 3 ≤ n →
      ∃ s, f i (none, a, b, r, out) = .ok (.done (some (out ++ [e1.symbol.toUInt8] ++ [e2.symbol.toUInt8] ++ [e3.symbol.toUInt8]), s)))
    (h3 : ∀ i a b (r : BackwardBits) out e1 e2, (table L c).entry a = .ok e1 → (table L c).entry b = .ok e2 → e1.numBits ≤ r.remaining → e2.numBits ≤ r.remaining - e1.numBits → out.length + 2 ≤ n →
      f i (none, a, b, r, out) = .ok (.yield (none, e1.baseline + r.peekValue e1.numBits, e2.baseline + (r.consume e1.numBits).peekValue e2.numBits, (r.consume e1.numBits).consume e2.numBits,
        out ++ [e1.symbol.toUInt8] ++ [e2.symbol.toUInt8]))) :
    ∀ (m i a b : Nat) (r : BackwardBits) (out : List UInt8) (ws : List Nat), a < 2 ^ L → b < 2 ^ L → Exact (cell L c) a b (below (Huff.stream (nums r.bytes)) r.remaining) ws →
      out.length + ws.length ≤ n → ws.length ≤ 2 * m + 1 → ∃ s, forIn (List.range' i m) ((none, a, b, r, out) : Pass) f = .ok (some (out ++ ws.map (·.toUInt8)), s)
  | 0, _, _, _, _, _, _, _, _, e, _, h => by have := e.two; omega
  | m + 1, i, a, b, r, out, ws, ha, hb, e, hn, hm => by
    have ea := entry_eq (c := c) ha
    have eb := entry_eq (c := c) hb
    rw [List.range'_succ, List.forIn_cons]
    generalize hB : below (Huff.stream (nums r.bytes)) r.remaining = bs at e
    have lb : bs.length = r.remaining := by rw [← hB, below_length]
    cases e with
    | last p =>
      obtain ⟨s, hs⟩ := h1 i a b r out _ _ ea eb (by simp only [List.length_nil] at lb; simp only; omega) (by simpa using hn)
      exact ⟨s, (then_ok hs).trans (by simp [pure, Except.pure])⟩
    | @next _ _ _ ws' p e =>
      have pk : value (cell L c a).bits bs = r.peekValue (cell L c a).bits := by rw [peek_value, hB]
      have hx : (cell L c a).base + r.peekValue (cell L c a).bits < 2 ^ L := by rw [← pk]; exact next_lt v ha _
      have ex := entry_eq (c := c) hx
      rw [pk] at e
      have lb' : (bs.drop (cell L c a).bits).length = r.remaining - (cell L c a).bits := by rw [List.length_drop, lb]
      have hB' : below (Huff.stream (nums r.bytes)) (r.remaining - (cell L c a).bits) = bs.drop (cell L c a).bits := by rw [← hB, below_drop]
      generalize bs.drop (cell L c a).bits = bs' at e lb' hB'
      cases e with
      | last q =>
        obtain ⟨s, hs⟩ := h2 i a b r out _ _ _ ea eb ex (by simp only; omega) (by simp only [List.length_nil] at lb'; simp only; omega) (by simpa using hn)
        exact ⟨s, (then_ok hs).trans (by simp [pure, Except.pure])⟩
      | @next _ _ _ ws'' q e =>
        have pk' : value (cell L c b).bits bs' = (r.consume (cell L c a).bits).peekValue (cell L c b).bits := by rw [peek_value, ← hB']; rfl
        have two := e.two
        simp only [List.length_cons] at hn hm
        have hs := h3 i a b r out _ _ ea eb (by simp only; omega) (by simp only; omega) (by omega)
        obtain ⟨s, hr⟩ := weights_loop v h1 h2 h3 m (i + 1) ((cell L c a).base + r.peekValue (cell L c a).bits) ((cell L c b).base + (r.consume (cell L c a).bits).peekValue (cell L c b).bits) ((r.consume (cell L c a).bits).consume (cell L c b).bits) (out ++ [(cell L c a).sym.toUInt8] ++ [(cell L c b).sym.toUInt8]) ws'' hx
          (by rw [← pk']; exact next_lt v hb _) (by rw [← pk']; have := e; rw [← hB', below_drop, hB'] at this; exact this) (by simp; omega) (by omega)
        exact ⟨s, (then_ok hs).trans (hr.trans (by simp))⟩

/-- **Upstream reads the same weights** from a stream that ends where it should. -/
theorem weights_ok {L : Nat} {c : List Int} {ws : List Nat} (v : Valid L c) (r : BackwardBits) (h : 2 * L ≤ r.remaining) (n : ws.length ≤ 255) (lt : ∀ w ∈ ws, w ≤ 11)
    (e : let bs := below (Huff.stream (nums r.bytes)) r.remaining; Exact (cell L c) (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) ws) :
    ∃ out, (table L c).decodeInterleaved2 r 255 = .ok out ∧ out.map (·.toNat) = ws := by
  have rd : ∀ (r : BackwardBits), L ≤ r.remaining → (table L c).initState r = .ok (value L (below (Huff.stream (nums r.bytes)) r.remaining), r.consume L) := fun r h => by
    show r.readValue L = _
    unfold BackwardBits.readValue; rw [ite_eq_right (by omega), peek_value]; rfl
  have r1 := rd r (by omega)
  have r2 := rd (r.consume L) (by show L ≤ r.remaining - L; omega)
  simp only at e
  have e' : Exact (cell L c) (value L (below (Huff.stream (nums r.bytes)) r.remaining)) (value L (below (Huff.stream (nums r.bytes)) (r.remaining - L))) (below (Huff.stream (nums r.bytes)) (r.remaining - L - L)) ws := by
    rw [below_drop, below_drop] at e; rwa [show r.remaining - L - L = r.remaining - 2 * L by omega]
  refine ⟨ws.map (·.toUInt8), ?_, ?_⟩
  · unfold Fse.Table.decodeInterleaved2
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    refine (then_ok r1).trans ((then_ok r2).trans ?_)
    have sz : [:255 + 2].size = 257 := by simp [Std.Legacy.Range.size]
    rw [sz]
    have lp := weights_loop (n := 255) (f := ?f) v ?_ ?_ ?_ 257 0 _ _ ((r.consume L).consume L) [] ws value_lt value_lt e' (by simpa using n) (by omega)
    · obtain ⟨s, hs⟩ := lp
      exact (then_ok hs).trans rfl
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
  · rw [List.map_map]
    refine (List.map_congr_left fun w hw => ?_).trans (List.map_id _)
    have := lt w hw
    simp only [Function.comp_apply, id, Nat.toUInt8, UInt8.toNat_ofNat']; omega

theorem halves_ok : ∀ (l : List UInt8) (k : List Nat), forIn (m := DecodeResult) l k (fun b s => pure (.yield (s ++ [bitField b.toNat 4 4, bitField b.toNat 0 4]))) =
    .ok (k ++ (l.map (·.toNat)).flatMap fun b => [b / 16, b % 16])
  | [], k => by simp [pure, Except.pure]
  | x :: l, k => by
    have := x.toNat_lt
    rw [List.forIn_cons]; refine (halves_ok l _).trans ?_
    simp only [field_eq, List.map_cons, List.flatMap_cons, List.append_assoc]
    rw [show x.toNat / 2 ^ 4 % 2 ^ 4 = x.toNat / 16 by omega, show x.toNat / 2 ^ 0 % 2 ^ 4 = x.toNat % 16 by omega]

/-- **Upstream reads the description of a Huffman table**, if it keeps to the stricter rules, and makes the table. -/
theorem header_ok {hdr ws t : List Nat} {c : Cursor} {T : Huffman.Table} (H : Header hdr ws) (h : left c = hdr ++ t) (B : Huffman.buildFromWeights ws 11 = .ok T) :
    ∃ c', Huffman.decodeHeader c Huffman.frameMaxCodeBits = .ok (T, c') ∧ left c' = t ∧ c'.pos = c.pos + hdr.length ∧ c'.bytes = c.bytes := by
  cases H with
  | direct a b lt =>
    obtain ⟨x, x1, x2, x3⟩ := readByte_ok h
    have pl := pairs_length ws
    obtain ⟨y, y1, y2, y3⟩ := readBytes_ok (n := (ws.length + 1) / 2) x3 pl
    refine ⟨_, ?_, y3, by simp only [List.length_cons, pl]; omega, rfl⟩
    unfold Huffman.decodeHeader
    refine (then_ok x2).trans ?_
    simp only [x1]
    rw [ite_eq_left (by omega), show 127 + ws.length - 127 = ws.length by omega]
    refine (then_ok y2).trans ?_
    simp only [← Array.forIn_toList]
    refine (then_ok (halves_ok _ _)).trans ?_
    rw [List.nil_append, show y.data.toList.map (·.toNat) = pairs ws from y1, pairs_halves ws fun w hw => by have := lt w hw; omega]
    exact (then_ok B).trans rfl
  | @fse tl _ cs L n s1 s2 s3 lt hL hc two P mark e =>
    obtain ⟨x, x1, x2, x3⟩ := readByte_ok h
    obtain ⟨y, y1, y2, y3⟩ := readBytes_ok (n := tl.length) x3 rfl
    obtain ⟨r, r1, r2, r3⟩ := describe (b := y) (k := .fseWeights) (top := 6) (m := 11) (by rw [y1]; exact P) hL hc two
    have v : Valid L cs := by
      obtain ⟨h5, bs, nb, -, -⟩ := P
      obtain ⟨s1, s2⟩ := nb.sum
      exact ⟨h5, s2, by omega⟩
    have z : nums (y.extract r.bytesConsumed y.size) = tl.drop n := by
      rw [nums_extract, y1, r2]; exact List.take_of_length_le (by rw [List.length_drop, ← y1, nums_length]; exact Nat.le_refl _)
    have mark' : (tl.drop n).getLastD 0 ≠ 0 := by rw [List.getLastD_eq_getLast?]; exact mark
    have bw := backward_eq (fun b hb => s2 b (List.mem_of_mem_drop hb)) mark'
    simp only [bw, below_length] at e
    obtain ⟨out, o1, o2⟩ := weights_ok v ⟨y.extract r.bytesConsumed y.size, Huff.start (tl.drop n), .fseWeights⟩ e.1 s3 lt (by simp only [z]; exact e.2)
    refine ⟨_, ?_, y3, by simp only [List.length_cons]; omega, rfl⟩
    unfold Huffman.decodeHeader
    refine (then_ok x2).trans ?_
    simp only [x1]
    rw [ite_eq_right (by omega)]
    refine (then_ok y2).trans ((then_ok r1).trans ?_)
    refine (then_ok (by rw [fromBytes_eq, z, ite_eq_right mark'])).trans ((then_ok o1).trans ?_)
    simp only [o2]
    exact (then_ok B).trans rfl
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Huff Zstd.Written

theorem peek_eq (r : BackwardBits) (L : Nat) : r.peekValue L = peek (stream (nums r.bytes)) r.remaining L := by
  unfold BackwardBits.peekValue peek; simp only [bitFieldAt_eq, Nat.shiftLeft_eq]
  generalize stream (nums r.bytes) = N
  rcases Nat.le_total L r.remaining with h | h
  · obtain ⟨d, e⟩ : ∃ d, r.remaining = d + L := ⟨r.remaining - L, by omega⟩
    rw [Nat.min_eq_left h, Nat.sub_self, Nat.pow_zero, Nat.mul_one, e, Nat.add_sub_cancel, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos L)]
  · obtain ⟨d, rfl⟩ : ∃ d, L = r.remaining + d := ⟨L - r.remaining, by omega⟩
    rw [Nat.min_eq_right h, Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.add_sub_cancel_left, Nat.pow_add, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_mul_right]

theorem symbols_loop {t : Huffman.Table} {lens out : List Nat} {L p : Nat} {b : ByteArray} {k : StreamKind} {f : Nat → BackwardBits × Array UInt8 → DecodeResult (ForInStep (BackwardBits × Array UInt8))}
    (K : Like t lens L) (D : Decodes ⟨L, entryOf t⟩ (stream (nums b)) p out)
    (hf : ∀ i r a e, t.entries[r.peekValue t.maxNumBits]? = some e → e.numBits ≠ 0 → e.numBits ≤ r.remaining → f i (r, a) = .ok (.yield (r.consume e.numBits, a.push e.symbol.toUInt8))) :
    ∃ a, forIn (List.range' 0 out.length) ((⟨b, p, k⟩, Array.mkEmpty out.length) : BackwardBits × Array UInt8) f = .ok (⟨b, 0, k⟩, a) ∧ nums ⟨a⟩ = out := by
  obtain ⟨s, h1, h2, h3⟩ := forIn_ok (f := f) (fun j s => s.1 = ⟨b, pos ⟨L, entryOf t⟩ (stream (nums b)) p j, k⟩ ∧ nums ⟨s.2⟩ = out.take j) (List.range' 0 out.length) 0 (⟨b, p, k⟩, Array.mkEmpty out.length)
    (fun j hj s ⟨e1, e2⟩ => by
      simp only [List.length_range', Nat.zero_add] at hj e1 e2 ⊢
      obtain ⟨r, a⟩ := s; simp only at e1 e2; subst e1
      obtain ⟨g1, g2⟩ := D.1 j hj
      have pk := peek_eq ⟨b, pos ⟨L, entryOf t⟩ (stream (nums b)) p j, k⟩ L
      simp only at pk g2
      have lt : peek (stream (nums b)) (pos ⟨L, entryOf t⟩ (stream (nums b)) p j) L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
      obtain ⟨e, he, s1, s2, s3⟩ := K.good _ lt
      have ev : entryOf t (peek (stream (nums b)) (pos ⟨L, entryOf t⟩ (stream (nums b)) p j) L) = e.numBits + 256 * e.symbol := entryOf_some he
      have l11 := K.log.2
      rw [ev] at g2
      refine ⟨_, hf _ _ _ e (by rw [K.log.1, pk]; exact he) (by omega) (by simp only; omega), ?_, ?_⟩
      · simp only [BackwardBits.consume, pos, ev]; congr 1; omega
      · unfold sym at g1; simp only [ev] at g1
        rw [List.take_add_one, List.getElem?_eq_getElem hj]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at g1
        unfold nums at e2 ⊢; simp only [Array.toList_push, List.map_append, e2]
        rw [g1]; simp only [List.map_cons, List.map_nil, Option.toList_some, Nat.toUInt8, UInt8.toNat_ofNat']; congr 2; omega)
    ⟨rfl, rfl⟩
  rw [List.length_range', Nat.zero_add] at h2 h3
  obtain ⟨r, a⟩ := s; simp only at h2 h3; subst h2
  rw [D.2] at h1
  exact ⟨a, h1, by rw [h3, List.take_length]⟩

/-- **Upstream gets the same symbols** from one stream. -/
theorem stream_ok {t : Huffman.Table} {lens out : List Nat} {L : Nat} {b : ByteArray} (K : Like t lens L) (mark : (nums b).getLastD 0 ≠ 0) (D : ∀ T, Reads T lens L → Decodes T (stream (nums b)) (start (nums b)) out) :
    ∃ r a s, BackwardBits.fromBytes .huffman b = .ok r ∧ t.decodeStream r out.length = .ok (a, s) ∧ nums ⟨a⟩ = out := by
  have D := D ⟨L, entryOf t⟩ K.reads
  suffices h : ∃ a, t.decodeStream ⟨b, start (nums b), .huffman⟩ out.length = .ok (a, ⟨b, 0, .huffman⟩) ∧ nums ⟨a⟩ = out by
    obtain ⟨a, h1, h2⟩ := h; exact ⟨_, a, _, by rw [fromBytes_eq, ite_eq_right mark], h1, h2⟩
  have lp := symbols_loop (k := .huffman) (f := ?f) K D ?_
  · obtain ⟨a, h1, h2⟩ := lp
    refine ⟨a, ?_, h2⟩
    unfold Huffman.Table.decodeStream
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rw [show [:out.length].size = out.length by simp [Std.Legacy.Range.size]]
    exact (then_ok h1).trans rfl
  · intro i r a e h1 h2 h3
    simp only [h1]
    rw [ite_eq_right (by simpa using h2), ite_eq_right (by omega)]; rfl

/-! ### Four streams -/
theorem four_parts {out : List Nat} {q : Nat} (h : out.length ≤ 4 * q) : out.take q ++ (out.drop q).take q ++ (out.drop (2 * q)).take q ++ (out.drop (3 * q)).take q = out := by
  have e : out.take (q + q + q + q) = out := List.take_of_length_le (by omega)
  rw [List.take_add, List.take_add, List.take_add] at e
  rwa [show q + q = 2 * q by omega, show 2 * q + q = 3 * q by omega] at e
theorem nums_append (a b : Array UInt8) : nums ⟨a ++ b⟩ = nums ⟨a⟩ ++ nums ⟨b⟩ := by simp [nums]
theorem two_bytes {a b : Nat} (ha : a < 256) (hb : b < 256) : le 2 (a + 256 * b) = [a, b] := by
  simp only [le]; rw [show (a + 256 * b) % 256 = a by omega, show (a + 256 * b) / 256 % 256 = b by omega]

/-- **Upstream gets the same bytes** from four streams. -/
theorem streams_ok {t : Huffman.Table} {lens out : List Nat} {L : Nat} {b : ByteArray} (K : Like t lens L) (h6 : 6 ≤ out.length) (D : ∀ T, Reads T lens L → Decodes4 T (nums b) out) :
    ∃ a, Literals.decode4Streams t b out.length = .ok a ∧ nums ⟨a⟩ = out := by
  have D0 := D _ K.reads
  have lt := nums_lt b
  have sz := D0.sizes.1
  have q3 := D0.sizes.2
  have q4 : out.length ≤ 4 * every out.length := by unfold every; omega
  have len := nums_length b
  have at6 := from4_pos (src := nums b) (i := 3)
  obtain ⟨a0, a1, a2, a3, a4, a5, rest, hr⟩ : ∃ a0 a1 a2 a3 a4 a5 rest, nums b = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by
    generalize nums b = l at sz at6
    rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, l⟩⟩⟩⟩⟩⟩
    case cons.cons.cons.cons.cons.cons => exact ⟨_, _, _, _, _, _, _, rfl⟩
    all_goals simp only [List.length_nil, List.length_cons] at sz; omega
  have f1 : from4 (nums b) 1 = 6 + (a0 + 256 * a1) := by rw [hr]; rfl
  have f2 : from4 (nums b) 2 = 6 + (a0 + 256 * a1) + (a2 + 256 * a3) := by rw [hr]; rfl
  have f3 : from4 (nums b) 3 = 6 + (a0 + 256 * a1) + (a2 + 256 * a3) + (a4 + 256 * a5) := by rw [hr]; rfl
  have b0 : a0 < 256 := lt _ (by rw [hr]; simp)
  have b1 : a1 < 256 := lt _ (by rw [hr]; simp)
  have b2 : a2 < 256 := lt _ (by rw [hr]; simp)
  have b3 : a3 < 256 := lt _ (by rw [hr]; simp)
  have b4 : a4 < 256 := lt _ (by rw [hr]; simp)
  have b5 : a5 < 256 := lt _ (by rw [hr]; simp)
  obtain ⟨c1, d1⟩ := readLE_ok (c := ⟨b, 0⟩) (n := 2) (v := a0 + 256 * a1) (t := a2 :: a3 :: a4 :: a5 :: rest) (by rw [two_bytes b0 b1, left, hr]; rfl) (by omega)
  obtain ⟨c2, d2⟩ := readLE_ok (n := 2) (v := a2 + 256 * a3) (t := a4 :: a5 :: rest) (by rw [two_bytes b2 b3, d1]; rfl) (by omega)
  obtain ⟨c3, d3⟩ := readLE_ok (n := 2) (v := a4 + 256 * a5) (t := rest) (by rw [two_bytes b4 b5, d2]; rfl) (by omega)
  -- One of the streams, from byte `o` on, of `z` bytes.
  have one : ∀ i o z n, i < 4 → from4 (nums b) i = 6 + o → (if i < 3 then from4 (nums b) (i + 1) else (nums b).length) = 6 + o + z → (slot out i).length = n →
      ∃ r a s, BackwardBits.fromBytes .huffman ((b.extract 6 b.size).extract o (o + z)) = .ok r ∧ t.decodeStream r n = .ok (a, s) ∧ nums ⟨a⟩ = slot out i := by
    intro i o z n hi e1 e2 e3
    have pe : nums ((b.extract 6 b.size).extract o (o + z)) = part (nums b) i := by
      unfold Huff.part; rw [e2, e1, nums_extract, nums_extract, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, List.take_take]
      have : 6 + o + z ≤ (nums b).length := by
        rw [← e2]; split
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (from4_mono (by omega)) sz)
        · exact Nat.le_refl _
      rw [Nat.min_eq_left (by omega)]
    subst e3
    exact stream_ok K (by rw [pe]; exact (D0.streams i hi).1) fun T r => by rw [pe]; exact ((D T r).streams i hi).2
  obtain ⟨r1, o1, s1, x1, y1, z1⟩ := one 0 0 (a0 + 256 * a1) (every out.length) (by decide) rfl (by rw [ite_eq_left (by decide), f1]) (by simp only [slot, List.length_take, List.length_drop]; omega)
  obtain ⟨r2, o2, s2, x2, y2, z2⟩ := one 1 (0 + (a0 + 256 * a1)) (a2 + 256 * a3) (every out.length) (by decide) (by rw [f1]; omega) (by rw [ite_eq_left (by decide), f2]; omega) (by simp only [slot, List.length_take, List.length_drop]; omega)
  obtain ⟨r3, o3, s3, x3, y3, z3⟩ := one 2 (0 + (a0 + 256 * a1) + (a2 + 256 * a3)) (a4 + 256 * a5) (every out.length) (by decide) (by rw [f2]; omega) (by rw [ite_eq_left (by decide), f3]; omega) (by simp only [slot, List.length_take, List.length_drop]; omega)
  obtain ⟨r4, o4, s4, x4, y4, z4⟩ := one 3 (0 + (a0 + 256 * a1) + (a2 + 256 * a3) + (a4 + 256 * a5)) (b.size - 6 - (a0 + 256 * a1) - (a2 + 256 * a3) - (a4 + 256 * a5)) (out.length - 3 * every out.length) (by decide) (by rw [f3]; omega)
    (by rw [ite_eq_right (by decide)]; omega) (by simp only [slot, List.length_take, List.length_drop]; omega)
  refine ⟨#[] ++ o1 ++ o2 ++ o3 ++ o4, ?_, ?_⟩
  · unfold Literals.decode4Streams
    rw [ite_eq_right (by unfold Literals.minFourStreamRegeneratedSize; omega)]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil]
    refine (then_ok c1).trans ((then_ok c2).trans ((then_ok c3).trans ?_))
    simp only
    rw [ite_eq_right (by omega)]
    change _ = Except.ok _
    have ev : (out.length + 3) / 4 = every out.length := rfl
    simp only [ev, x1, y1, x2, y2, x3, y3, x4, y4, bind, Except.bind, pure, Except.pure]
  · rw [nums_append, nums_append, nums_append, nums_append, z1, z2, z3, z4]
    refine Eq.trans ?_ (four_parts q4)
    simp only [slot, Nat.mul_comm (every _), Nat.zero_mul, List.drop_zero, Nat.one_mul]; rfl
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Huff Zstd.Written Zstd.Literals

theorem peek_ok {b : ByteArray} {v : Nat} {t : List Nat} (h : nums b = v :: t) : ∃ x : UInt8, x.toNat = v ∧ (⟨b, 0⟩ : Cursor).peekByte = some x := by
  obtain ⟨x, h1, h2, -⟩ := readByte_ok (c := ⟨b, 0⟩) (v := v) (t := t) (by rw [left, h]; rfl)
  refine ⟨x, h1, ?_⟩
  unfold Cursor.readByte at h2; unfold Cursor.peekByte; simp only at h2 ⊢
  cases q : b[0]? with
  | none => rw [q] at h2; cases h2
  | some y => rw [q] at h2; simp only [Except.ok.injEq, Prod.mk.injEq] at h2; rw [h2.1]
theorem start_left {b : ByteArray} : left ⟨b, 0⟩ = nums b := rfl

/-- The header of literals that are not compressed. -/
theorem sized_ok {b : ByteArray} {ty n : Nat} {h t : List Nat} (ht : ty < 2) (s : Sized ty n h) (e : nums b = h ++ t) :
    ∃ c, parseHeader b = .ok (⟨.ofNat ty, n, 0, 1, h.length⟩, c) ∧ left c = t := by
  have kind : (LiteralsBlockType.ofNat ty == .raw || LiteralsBlockType.ofNat ty == .rle) = true := by
    obtain rfl | rfl : ty = 0 ∨ ty = 1 := by omega
    all_goals rfl
  rcases s with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩
  · obtain ⟨x, x1, x2⟩ := peek_ok (b := b) (v := (ty + 8 * n) % 256) (t := t) e
    obtain ⟨r1, r2⟩ := readLE_ok (c := ⟨b, 0⟩) (n := 1) (v := ty + 8 * n) e (by omega)
    refine ⟨_, ?_, r2⟩
    unfold parseHeader; simp only [x2, x1, field_eq]
    rw [show (ty + 8 * n) % 256 / 2 ^ 0 % 2 ^ 2 = ty by omega]
    obtain q | q : (ty + 8 * n) % 256 / 2 ^ 2 % 2 ^ 2 = 0 ∨ (ty + 8 * n) % 256 / 2 ^ 2 % 2 ^ 2 = 2 := by omega
    all_goals
      simp only [q, kind, ite_true]; refine (then_ok r1).trans ?_
      simp only [le_length]; rw [show (ty + 8 * n) / 2 ^ 3 % 2 ^ 5 = n by omega]; rfl
  · obtain ⟨x, x1, x2⟩ := peek_ok (b := b) (v := (ty + 4 + 16 * n) % 256) e
    obtain ⟨r1, r2⟩ := readLE_ok (c := ⟨b, 0⟩) (n := 2) (v := ty + 4 + 16 * n) e (by omega)
    refine ⟨_, ?_, r2⟩
    unfold parseHeader; simp only [x2, x1, field_eq]
    rw [show (ty + 4 + 16 * n) % 256 / 2 ^ 0 % 2 ^ 2 = ty by omega]
    have q : (ty + 4 + 16 * n) % 256 / 2 ^ 2 % 2 ^ 2 = 1 := by omega
    simp only [q, kind, ite_true]; refine (then_ok r1).trans ?_
    simp only [le_length]; rw [show (ty + 4 + 16 * n) / 2 ^ 4 % 2 ^ 12 = n by omega]; rfl
  · obtain ⟨x, x1, x2⟩ := peek_ok (b := b) (v := (ty + 12 + 16 * n) % 256) e
    obtain ⟨r1, r2⟩ := readLE_ok (c := ⟨b, 0⟩) (n := 3) (v := ty + 12 + 16 * n) e (by omega)
    refine ⟨_, ?_, r2⟩
    unfold parseHeader; simp only [x2, x1, field_eq]
    rw [show (ty + 12 + 16 * n) % 256 / 2 ^ 0 % 2 ^ 2 = ty by omega]
    have q : (ty + 12 + 16 * n) % 256 / 2 ^ 2 % 2 ^ 2 = 3 := by omega
    simp only [q, kind, ite_true]; refine (then_ok r1).trans ?_
    simp only [le_length]; rw [show (ty + 12 + 16 * n) / 2 ^ 4 % 2 ^ 20 = n by omega]; rfl

/-- And that of compressed ones. -/
theorem sizes_ok {b : ByteArray} {ty n size : Nat} {four : Bool} {h t : List Nat} (ht : ty = 2 ∨ ty = 3) (s : Sizes ty four n size h) (e : nums b = h ++ t) :
    ∃ c, parseHeader b = .ok (⟨.ofNat ty, n, size, if four then 4 else 1, h.length⟩, c) ∧ left c = t ∧ c.pos = h.length := by
  have kind : (LiteralsBlockType.ofNat ty == .raw || LiteralsBlockType.ofNat ty == .rle) = false := by
    rcases ht with rfl | rfl <;> rfl
  rcases s with ⟨hn, hs, rfl⟩ | ⟨rfl, ⟨hn, hs, rfl⟩ | ⟨hn, hs, rfl⟩⟩
  · generalize hv : ty + (if four = true then 4 else 0) + 16 * n + 2 ^ 14 * size = v at e
    have hf : (if four = true then 4 else 0) = 4 * four.toNat := by cases four <;> rfl
    have ft : four.toNat < 2 := four.toNat_lt
    rw [hf] at hv
    obtain ⟨x, x1, x2⟩ := peek_ok (b := b) (v := v % 256) e
    obtain ⟨r1, r2⟩ := readLE_ok (c := ⟨b, 0⟩) (n := 3) (v := v) e (by omega)
    refine ⟨_, ?_, r2, by simp only [hf, hv, le_length]⟩
    unfold parseHeader; simp only [x2, x1, field_eq]
    rw [show v % 256 / 2 ^ 0 % 2 ^ 2 = ty by omega]
    have q : v % 256 / 2 ^ 2 % 2 ^ 2 = four.toNat := by omega
    cases four
    all_goals
      simp only [Bool.toNat_false, Bool.toNat_true] at q
      simp only [q, kind]; refine (then_ok r1).trans ?_
      simp only [le_length]; rw [show v / 2 ^ 4 % 2 ^ 10 = n by omega, show v / 2 ^ 14 % 2 ^ 10 = size by omega]; rfl
  · generalize hv : ty + 8 + 16 * n + 2 ^ 18 * size = v at e
    obtain ⟨x, x1, x2⟩ := peek_ok (b := b) (v := v % 256) e
    obtain ⟨r1, r2⟩ := readLE_ok (c := ⟨b, 0⟩) (n := 4) (v := v) e (by omega)
    refine ⟨_, ?_, r2, by simp only [le_length]⟩
    unfold parseHeader; simp only [x2, x1, field_eq]
    rw [show v % 256 / 2 ^ 0 % 2 ^ 2 = ty by omega]
    have q : v % 256 / 2 ^ 2 % 2 ^ 2 = 2 := by omega
    simp only [q, kind]; refine (then_ok r1).trans ?_
    simp only [le_length]; rw [show v / 2 ^ 4 % 2 ^ 14 = n by omega, show v / 2 ^ 18 % 2 ^ 14 = size by omega]; rfl
  · generalize hv : ty + 12 + 16 * n + 2 ^ 22 * size = v at e
    obtain ⟨x, x1, x2⟩ := peek_ok (b := b) (v := v % 256) e
    obtain ⟨r1, r2⟩ := readLE_ok (c := ⟨b, 0⟩) (n := 5) (v := v) e (by omega)
    refine ⟨_, ?_, r2, by simp only [le_length]⟩
    unfold parseHeader; simp only [x2, x1, field_eq]
    rw [show v % 256 / 2 ^ 0 % 2 ^ 2 = ty by omega]
    have q : v % 256 / 2 ^ 2 % 2 ^ 2 = 3 := by omega
    simp only [q, kind]; refine (then_ok r1).trans ?_
    simp only [le_length]; rw [show v / 2 ^ 4 % 2 ^ 18 = n by omega, show v / 2 ^ 22 % 2 ^ 18 = size by omega]; rfl

/-- Upstream has the Huffman table that our decoder has. It may have one where ours has none. -/
def Held (o : Tree) (t : Option Huffman.Table) : Prop := ∀ lens L, o = some (lens, L) → ∃ T, t = some T ∧ Like T lens L

/-- What upstream does behind the header of compressed literals and the description of the table. -/
def tailOf (h : LiteralsSectionHeader) (t : Option Huffman.Table) (table : Huffman.Table) (c : Cursor) : DecodeResult (Array UInt8 × Option Huffman.Table × Nat) := do
  let (streams, _) ← c.readBytes (h.compressedSize - (c.pos - h.headerSize))
  let literals ← if h.numStreams == 1 then do
      let reader ← BackwardBits.fromBytes .huffman streams
      let (decoded, _) ← table.decodeStream reader h.regeneratedSize
      pure decoded
    else decode4Streams table streams h.regeneratedSize
  if literals.size != h.regeneratedSize then
    throw .impossible
  return (literals, if h.blockType == .compressed then some table else t, h.headerSize + h.compressedSize)

theorem tail_ok {h : LiteralsSectionHeader} {t : Option Huffman.Table} {T : Huffman.Table} {c : Cursor} {four : Bool} {data lits lens rest : List Nat} {L : Nat} (K : Like T lens L) (s : Streams four [] data lits lens L)
    (hc : left c = data ++ rest) (hs : h.compressedSize - (c.pos - h.headerSize) = data.length) (hn : h.numStreams = if four then 4 else 1) (hr : h.regeneratedSize = lits.length) :
    ∃ a, tailOf h t T c = .ok (a, if h.blockType == .compressed then some T else t, h.headerSize + h.compressedSize) ∧ nums ⟨a⟩ = lits := by
  obtain ⟨x, x1, x2, -⟩ := readBytes_ok (n := data.length) hc rfl
  have fin : ∀ a : Array UInt8, nums ⟨a⟩ = lits → ¬ (a.size != h.regeneratedSize) = true := fun a a2 => by
    have z : a.size = h.regeneratedSize := by rw [hr, ← a2, nums_length]; rfl
    simpa using z
  unfold Streams at s
  cases four with
  | false =>
    obtain ⟨bs, e, -, m, D⟩ := s
    rw [List.nil_append] at e; subst e; rw [← x1] at m D
    obtain ⟨r, a, q, h1, h2, h3⟩ := stream_ok K m D
    refine ⟨a, ?_, h3⟩
    unfold tailOf; rw [hs]
    refine (then_ok x2).trans ?_
    simp only
    rw [ite_eq_left (by rw [hn]; rfl)]
    refine (then_ok h1).trans ((then_ok (by rw [hr]; exact h2)).trans ?_)
    simp only [pure_bind]
    rw [ite_eq_right (fin a h3)]; rfl
  | true =>
    obtain ⟨h6, bs, e, -, D⟩ := s
    rw [List.nil_append] at e; subst e; rw [← x1] at D
    obtain ⟨a, h1, h2⟩ := streams_ok K h6 D
    refine ⟨a, ?_, h2⟩
    unfold tailOf; rw [hs]
    refine (then_ok x2).trans ?_
    simp only
    rw [ite_eq_right (by rw [hn]; decide)]
    refine (then_ok (by rw [hr]; exact h1)).trans ?_
    rw [ite_eq_right (fin a h2)]; rfl

theorem streams_ne {four : Bool} {data lits lens : List Nat} {L : Nat} {T : Table} (R : Reads T lens L) (s : Streams four [] data lits lens L) : data.length ≠ 0 := by
  unfold Streams at s; intro z; rw [List.length_eq_zero_iff] at z; subst z
  cases four with
  | false => obtain ⟨bs, e, -, m, -⟩ := s; rw [List.nil_append] at e; subst e; exact m rfl
  | true => obtain ⟨-, bs, e, -, D⟩ := s; rw [List.nil_append] at e; subst e; have := (D T R).sizes.1; simp at this

/-- **Upstream reads a section of literals as ours**: it gets the same bytes, and keeps the same table. -/
theorem literals_ok {old new : Tree} {t : Option Huffman.Table} {out lits rest : List Nat} {b : ByteArray} (l : Written.Literals old new out lits) (e : nums b = out ++ rest) (k : Held old t) :
    ∃ a t', decodeLiterals t b = .ok (a, t', out.length) ∧ nums ⟨a⟩ = lits ∧ Held new t' := by
  cases l with
  | @raw h _ s =>
    rw [List.append_assoc] at e
    obtain ⟨c, c1, c2⟩ := sized_ok (by decide) s e
    obtain ⟨x, x1, x2, -⟩ := readBytes_ok (n := lits.length) c2 rfl
    refine ⟨x.data, t, ?_, x1, k⟩
    unfold decodeLiterals
    refine (then_ok c1).trans ((then_ok x2).trans ?_)
    rw [List.length_append]; rfl
  | @rle h v n hn s =>
    rw [List.append_assoc] at e
    obtain ⟨c, c1, c2⟩ := sized_ok (by decide) s e
    obtain ⟨x, x1, x2, -⟩ := readByte_ok (v := v) (t := rest) c2
    refine ⟨Array.replicate n x, t, ?_, by simp [nums, x1], k⟩
    unfold decodeLiterals
    refine (then_ok c1).trans ((then_ok x2).trans ?_)
    rw [List.length_append]; rfl
  | @packed h four out _ lens L s B =>
    rw [List.append_assoc] at e
    obtain ⟨ws, data, tk, W, rfl, -, -, st, ⟨Q, R⟩, hdr, rfl, H⟩ := B
    obtain ⟨c, c1, c2, c3⟩ := sizes_ok (.inl rfl) s e
    generalize hq : (if four = true then 4 else 1) = q at c1
    rw [List.append_assoc] at c2
    have C : Codes ws := by obtain ⟨_, _, _, _, h, _⟩ := tk; exact h
    have n256 : ws.length ≤ 256 := by
      have : ws.dropLast.length ≤ 255 := by cases H <;> omega
      rw [List.length_dropLast] at this; omega
    obtain ⟨T, T1, T2⟩ := huffman W C n256
    obtain ⟨c', d1, d2, d3, -⟩ := header_ok H c2 T1
    have ne := streams_ne R st
    obtain ⟨a, a1, a2⟩ := tail_ok (h := ⟨.ofNat 2, lits.length, (hdr ++ data).length, q, h.length⟩) (t := t) T2 st d2 (by simp only [d3, c3, List.length_append]; omega) hq.symm rfl
    refine ⟨a, some T, ?_, a2, fun _ _ h => by cases h; exact ⟨T, rfl, T2⟩⟩
    unfold decodeLiterals
    refine (then_ok c1).trans ?_
    simp only
    rw [ite_eq_right (by decide), ite_eq_right (by simp only [List.length_append, beq_iff_eq]; omega)]
    refine (then_ok d1).trans ?_
    simp only [pure_bind]
    rw [ite_eq_right (by simp only [d3, c3, List.length_append]; omega), List.length_append (as := h)]
    exact a1
  | @again h four out _ lens L o s st =>
    rw [List.append_assoc] at e
    obtain ⟨c, c1, c2, c3⟩ := sizes_ok (.inr rfl) s e
    generalize hq : (if four = true then 4 else 1) = q at c1
    obtain ⟨T, rfl, T2⟩ := k _ _ o
    have ne := streams_ne T2.reads st
    obtain ⟨a, a1, a2⟩ := tail_ok (h := ⟨.ofNat 3, lits.length, out.length, q, h.length⟩) (t := some T) T2 st c2 (by simp only [c3]; omega) hq.symm rfl
    refine ⟨a, some T, ?_, a2, k⟩
    unfold decodeLiterals
    refine (then_ok c1).trans ?_
    simp only
    rw [ite_eq_right (by decide), ite_eq_right (by simp only [beq_iff_eq]; omega)]
    simp only [pure_bind]
    rw [ite_eq_right (by decide), ite_eq_right (by simp only [c3]; omega), List.length_append (as := h)]
    exact a1
end Zstd.Upstream
