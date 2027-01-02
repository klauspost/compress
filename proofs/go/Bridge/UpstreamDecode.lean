import Bridge.UpstreamBlock
import Bridge.StartFacts
/-! Upstream decodes and executes the sequences of a block exactly when our claims about zstd's decoders say that they do. -/
namespace Zstd.Upstream
open Zstd.Bits Zstd.Written Zstd.Seq Zstd.Dec

theorem offset_back {v ll o : Nat} {r : Prev} {R : Execution.Reps} (h : Execution.resolveOffset (reps r) ll v = .ok (o, R)) : ∃ r', R = reps r' ∧ offset v ll r = (o, r') := by
  by_cases z : v = 0
  · subst z; cases h
  unfold Execution.resolveOffset at h; unfold offset
  rw [ite_eq_right (by simpa using z)] at h
  by_cases c : 3 < v
  · rw [ite_eq_left c] at h; cases h; rw [ite_eq_left c]; exact ⟨⟨v - 3, r.r1, r.r2⟩, rfl, rfl⟩
  · rw [ite_eq_right c] at h; rw [ite_eq_right c]
    by_cases y : ll = 0
    · subst y
      obtain rfl | rfl | rfl : v = 1 ∨ v = 2 ∨ v = 3 := by omega
      · cases h; exact ⟨⟨r.r2, r.r1, r.r3⟩, rfl, rfl⟩
      · cases h; exact ⟨⟨r.r3, r.r1, r.r2⟩, rfl, rfl⟩
      · have h : (if ((reps r).repeatOffset1 == 0 || (reps r).repeatOffset1 - 1 == 0) = true then (throw DecodeError.repeatOffsetUnderflow : DecodeResult (Nat × Execution.Reps)) else
            pure (r.r1 - 1, ⟨r.r1 - 1, r.r1, r.r2⟩)) = .ok (o, R) := by
          rw [← h]; split <;> rfl
        split at h <;> cases h
        exact ⟨⟨r.r1 - 1, r.r1, r.r2⟩, rfl, rfl⟩
    · rw [ite_eq_right y]
      obtain rfl | rfl | rfl : v = 1 ∨ v = 2 ∨ v = 3 := by omega
      all_goals simp [y] at h
      · cases h; exact ⟨r, rfl, rfl⟩
      · cases h; exact ⟨⟨r.r2, r.r1, r.r3⟩, rfl, rfl⟩
      · cases h; exact ⟨⟨r.r3, r.r1, r.r2⟩, rfl, rfl⟩

theorem bind_back {α β : Type} {e : DecodeResult α} {f : α → DecodeResult β} {b : β} (h : (e >>= f) = .ok b) : ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem check_back {off w kept made : Nat} (h : Execution.checkOffset strictestConfig off w kept made = .ok ()) : off ≠ 0 ∧ off ≤ kept ∧ (off ≤ w ∨ made < w) := by
  unfold Execution.checkOffset at h
  by_cases a : off = 0
  · rw [ite_eq_left (by simpa using a)] at h; cases h
  rw [ite_eq_right (by simpa using a)] at h
  by_cases b : kept < off
  · rw [ite_eq_left b] at h; cases h
  rw [ite_eq_right b] at h
  by_cases c : w < off ∧ w ≤ made
  · rw [ite_eq_left (by simpa [strictestConfig] using c)] at h; cases h
  omega

/-- What a turn of the loop that has no error did. -/
theorem one_back {w lim : Nat} {h : History} {lits : ByteArray} {q : Num} {s : Out} {t : ForInStep Out} (e : one strictestConfig w lim h lits (conv' q) s = .ok t) : s.2.1 + q.ll ≤ lits.size ∧
    ∃ x out, let mid := s.1 ++ (lits.extract s.2.1 (s.2.1 + q.ll)).data
      Execution.resolveOffset s.2.2 q.ll q.off = .ok x ∧ Execution.checkOffset strictestConfig x.1 w (h.size + mid.size) (h.decodedSize + mid.size) = .ok () ∧
      forIn (List.range' 0 q.ml) mid (grow h x.1) = .ok out ∧ t = .yield (out, s.2.1 + q.ll, x.2) := by
  unfold one at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i a _
  simp only [conv'] at a
  unfold rest at e
  obtain ⟨x, e1, e⟩ := bind_back e
  obtain ⟨u, e2, e⟩ := bind_back e
  split at e
  · cases e
  obtain ⟨out, e3, e⟩ := bind_back e
  cases e
  have sz : [:q.ml].size = q.ml := by simp [Std.Legacy.Range.size]
  simp only [conv', sz] at e1 e2 e3
  exact ⟨by omega, x, out, e1, e2, e3, rfl⟩

/-- If upstream has no error, our claims have none. -/
theorem exec_back {w lim dict made n : Nat} {h : History} {all : List UInt8} (B : Behind h all w dict made n) (lits : ByteArray) : ∀ (l : List Num) (out : Array UInt8) (pos : Nat) (prev : Prev) (s : Out),
    pos ≤ lits.size → out.size + (l.map (·.ml)).sum + (lits.size - pos) = n → forIn (l.map conv') (out, pos, reps prev) (one strictestConfig w lim h lits) = .ok s →
    s.2.1 ≤ lits.size ∧ s.1.size + (lits.size - s.2.1) = n ∧ ∃ sq r lf, s.2.2 = reps r ∧ resolve l prev (lits.size - pos) = some (sq, r, lf) ∧
      (dict = 0 ∨ made + n ≤ w → ∃ x, exec (w + dict) sq (oc (lits.data.toList.drop pos)) (oc all ++ oc out.toList) = some x)
  | [], out, pos, prev, s, hp, hz, e => by
    cases e; exact ⟨hp, by simpa using hz, [], prev, _, rfl, rfl, fun _ => ⟨_, rfl⟩⟩
  | q :: l, out, pos, prev, s, hp, hz, e => by
    rw [List.map_cons, List.forIn_cons] at e
    obtain ⟨t, e1, e⟩ := bind_back e
    obtain ⟨hl, ⟨off, R⟩, out', e2, e3, e4, rfl⟩ := one_back e1
    simp only at hl e2 e3 e4 e
    obtain ⟨prev', rfl, ho⟩ := offset_back e2
    obtain ⟨c1, c2, c3⟩ := check_back e3
    have ls : lits.data.toList.length = lits.size := rfl
    have E : (lits.extract pos (pos + q.ll)).data.toList = (lits.data.toList.drop pos).take q.ll := by
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]; congr 1; omega
    generalize hm : out ++ (lits.extract pos (pos + q.ll)).data = mid at *
    have ml' : mid.toList = out.toList ++ (lits.data.toList.drop pos).take q.ll := by rw [← hm, Array.toList_append, E]
    have ms : mid.size = out.size + q.ll := by
      rw [← Array.length_toList, ml', List.length_append, List.length_take, List.length_drop, ls, Array.length_toList]; omega
    obtain ⟨out2, y1, y2, y3⟩ := copy_ok B.toEnds' (off := off) (by omega) q.ml 0 mid c2
    cases y1.symm.trans e4
    simp only [List.map_cons, List.sum_cons] at hz
    obtain ⟨t1, t2, sq, r, lf, t3, t4, t5⟩ := exec_back B lits l out' (pos + q.ll) prev' s hl (by omega) e
    refine ⟨t1, t2, ⟨q.ll, q.ml, off⟩ :: sq, r, lf, t3, ?_, fun hd => ?_⟩
    · simp only [resolve, ho]
      rw [ite_eq_right (by omega), show lits.size - pos - q.ll = lits.size - (pos + q.ll) by omega, t4]; rfl
    · obtain ⟨x, t5⟩ := t5 hd
      refine ⟨x, ?_⟩
      have bz := B.size; have bt := B.total; have bs := B.some'; have bd := B.decoded
      rw [exec, ite_eq_right]
      · rw [← t5, ← y2, ml', ← List.drop_drop]; simp [oc, List.map_take, List.map_drop]
      · simp only [List.length_map, List.length_drop, List.length_append, Array.length_toList, ls]; omega

theorem resolve_size : ∀ {l : List Num} {prev r : Prev} {lits left : Nat} {sq : List Seq}, resolve l prev lits = some (sq, r, left) → Dec.made sq + left = (l.map (·.ml)).sum + lits
  | [], _, _, _, _, _, h => by cases h; simp [Dec.made]
  | q :: l, prev, r, lits, left, sq, h => by
    simp only [resolve] at h
    split at h
    · cases h
    obtain ⟨⟨sq', r', lf'⟩, hu, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have := resolve_size hu
    simp only [Dec.made, List.map_cons, List.sum_cons] at *; omega

/-- **Upstream makes something of the sequences exactly when we do, and then the same.** -/
theorem exec_iff {w lim dict made : Nat} {h : History} {all : List UInt8} {lits : ByteArray} {l : List Num} {prev : Prev} (f : Fair l) (B : Behind h all w dict made ((l.map (·.ml)).sum + lits.size))
    (hd : ∀ x, resolve l prev lits.size = some x → (l.map (·.ml)).sum + lits.size ≤ lim → dict = 0 ∨ made + ((l.map (·.ml)).sum + lits.size) ≤ w) {new : Array UInt8} {R : Execution.Reps} :
    Execution.executeSequences strictestConfig w lim h lits (l.map conv').toArray (reps prev) = .ok (new, R) ↔
    ∃ sq r left lt o, resolve l prev lits.size = some (sq, r, left) ∧ R = reps r ∧ exec (w + dict) sq (oc lits.data.toList) (oc all) = some (lt, o) ∧ o ++ lt = oc all ++ oc new.toList ∧ (l.map (·.ml)).sum + lits.size ≤ lim := by
  have ls : lits.data.toList.length = lits.size := rfl
  have E : Execution.executeSequences strictestConfig w lim h lits (l.map conv').toArray (reps prev) = (forIn (l.map conv') ((#[] : Array UInt8), 0, reps prev) (one strictestConfig w lim h lits)) >>= fun s =>
      if s.1.size + (lits.size - s.2.1) > lim then .error .decompressedBlockTooLarge else .ok (s.1 ++ (lits.extract s.2.1 lits.size).data, s.2.2) := by
    unfold Execution.executeSequences
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', ← Array.forIn_toList]
    refine congrArg _ (funext fun s => ?_)
    split <;> rfl
  have last : ∀ pos, pos ≤ lits.size → (lits.extract pos lits.size).data.toList = lits.data.toList.drop pos := fun pos _ => by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le (by rw [List.length_drop, ls]; exact Nat.le_refl _)]
  have win : dict = 0 ∨ made + ((l.map (·.ml)).sum + lits.size) ≤ w → reach w dict (made + ((l.map (·.ml)).sum + lits.size)) = w + dict := fun hd => by unfold reach; split <;> omega
  rw [E]
  constructor
  · intro e
    obtain ⟨⟨out, pos, R'⟩, e1, e⟩ := bind_back e
    obtain ⟨t1, t2, sq, r, lf, t3, t4, t5⟩ := exec_back B lits l #[] 0 prev _ (Nat.zero_le _) (by simp) e1
    simp only at t1 t2 t3 e
    split at e
    · cases e
    cases e
    have hn : (l.map (·.ml)).sum + lits.size ≤ lim := by omega
    have hd := hd _ (by simpa using t4) hn
    obtain ⟨⟨lt, o⟩, t5⟩ := t5 hd
    obtain ⟨out', pos', u1, u2, u3, u4, u5⟩ := exec_ok B lits hn l #[] 0 prev r sq lf lt o f (Nat.zero_le _) (by simp) t4 (by rw [win hd]; exact t5)
    cases u1.symm.trans e1
    refine ⟨sq, r, lf, lt, o, by simpa using t4, t3, by simpa using t5, ?_, hn⟩
    rw [u2, u3, Array.toList_append, last _ u4]; simp [oc]
  · rintro ⟨sq, r, lf, lt, o, m1, rfl, m2, m3, hn⟩
    have hd := hd _ m1 hn
    obtain ⟨out', pos', u1, u2, u3, u4, u5⟩ := exec_ok B lits hn l #[] 0 prev r sq lf lt o f (Nat.zero_le _) (by simp) (by simpa using m1) (by rw [win hd]; simpa using m2)
    refine (then_ok u1).trans ?_
    simp only
    rw [ite_eq_right (by omega)]
    rw [u2, u3, List.append_assoc] at m3
    have m3 := List.append_cancel_left m3
    rw [← List.map_append] at m3
    have m3 := (List.map_inj_right fun _ _ h => UInt8.toBitVec_inj.1 h).1 m3
    have : out' ++ (lits.extract pos' lits.size).data = new := Array.toList_inj.1 (by rw [Array.toList_append, last _ u4, m3])
    rw [this]

theorem few_codes {L : Nat} {c : List Int} (v : Fse.Valid L c) (h : (c.filter (· ≠ 0)).length < 2) : Fse.buildTable c L = .error .badDistribution := by
  unfold Fse.buildTable
  have few : c.countP (· != 0) < 2 := by
    rw [List.countP_eq_length_filter, show c.filter (· != 0) = c.filter (· ≠ 0) from List.filter_congr fun x _ => by simp [bne, Bool.beq_eq_decide_eq]]; exact h
  rw [ite_eq_right (by have := v.log.1; simp [Fse.minAccuracyLog]; omega), ite_eq_right (by simp [points_eq v.least, v.sum]), ite_eq_left few]; rfl
/-- Upstream has the table of `k`. -/
theorem Builds.kept {k : Kept} {t : Fse.Table} (h : Builds k t) : k.Good ∧ t = kept k := by
  cases h with
  | rle => exact ⟨trivial, rfl⟩
  | @fse L c t v e =>
    refine ⟨v, ?_⟩
    by_cases two : 2 ≤ (c.filter (· ≠ 0)).length
    · exact Except.ok.inj (e.symm.trans (build v two))
    · rw [few_codes v (by omega)] at e; cases e

variable {g : In} {b : Sync.Block} {most : Nat} {k : Part → Kept} {t : Part → Fse.Table} {bs lits dict : ByteArray} {before : Array UInt8} {w : Nat}
/-- What we say of the block, and that it isn't too large. -/
def Ours (g : In) (b : Sync.Block) (most : Nat) (r : Prev) (o : List (BitVec 8)) : Prop :=
  ∃ l x l' w', b.result g = some ((l, x), l', w') ∧ x.p = 0 ∧ r = x.r ∧ made l + x.lits ≤ most ∧ w' ++ l' = o

theorem Fronts.exact (F : Fronts g b most k t bs lits dict before w) (new : Array UInt8) (R : Execution.Reps) :
    run t bs b.n w most (History.forBlock dict before w) lits g.prev = .ok (new, R) ↔ ∃ r, R = reps r ∧ Ours g b most r (Exe.by8 b.his ++ Exe.by8 b.out ++ oc new.toList) := by
  obtain ⟨⟨s1, s2, s3⟩, tb, fl, fh, fw, fn⟩ := F
  have al : ∀ p, Alike p (t p) (g.log p) (g.table p) := fun p => by
    obtain ⟨a, b, c⟩ := tb p; obtain ⟨a1, a2⟩ := a.kept
    rw [a2, ← b]; exact alike a1 (by rw [b]; exact c)
  have dec := fun n lits => s3.sequences s2 n lits
  have S := sequences_eq (al .ll) (al .off) (al .ml) bs b.n
  have ln : b.lits.length = lits.size := by rw [fl, nums_length]
  have hs : Exe.by8 b.his ++ Exe.by8 b.out = oc (dict.data.toList ++ before.toList) := by
    rw [Exe.by8, Exe.by8, ← List.map_append, fh, List.map_append, oct_nums, oct_nums]; simp [oc]
  have li : Exe.by8 b.lits = oc lits.data.toList := by rw [fl]; exact oct_nums _
  have U : run t bs b.n w most (History.forBlock dict before w) lits g.prev = ((BackwardBits.fromBytes .sequences bs).bind (fun r => Sequences.decodeSequences (t .ll) (t .off) (t .ml) r b.n)) >>= fun q =>
      Execution.executeSequences strictestConfig w most (History.forBlock dict before w) lits q (reps g.prev) := by
    unfold run; cases BackwardBits.fromBytes .sequences bs <;> rfl
  have O : ∀ r o, Ours g b most r o ↔ ∃ l, reads g.table g.log (nums bs) b.n = some l ∧ ∃ sq left lt o', resolve l g.prev lits.size = some (sq, r, left) ∧
      exec (w + dict.size) sq (oc lits.data.toList) (oc (dict.data.toList ++ before.toList)) = some (lt, o') ∧ o' ++ lt = o ∧ made sq + left ≤ most := fun r o => by
    unfold Ours Sync.Block.result
    simp only [bind, dec, s1, ln, hs, li, fw]
    constructor
    · rintro ⟨sq, ⟨p, s, r', left⟩, lt, o', e, h1, h2, h3, h4⟩
      simp only at h1 h2 h3; subst h1 h2
      obtain ⟨⟨sq1, x1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨⟨lt1, o1⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      obtain ⟨l, r1, r2⟩ := reads_iff.1 ⟨s, e1⟩
      exact ⟨l, r1, sq, left, lt, o', r2, e2, h4, h3⟩
    · rintro ⟨l, r1, sq, left, lt, o', r2, e2, h4, h3⟩
      obtain ⟨s, e1⟩ := reads_iff.2 ⟨l, r1, r2⟩
      exact ⟨sq, ⟨0, s, r, left⟩, lt, o', by rw [e1]; simp only [Option.bind_some, e2], rfl, rfl, h3, h4⟩
  rw [U, hs]
  simp only [O]
  cases hr : reads g.table g.log (nums bs) b.n with
  | none =>
    rw [hr] at S; obtain ⟨e, S⟩ := S; rw [S]
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, h, _⟩ => (by cases h)⟩
  | some l =>
    rw [hr] at S; simp only at S; rw [S]
    have X := exec_iff (prev := g.prev) (lits := lits) (lim := most) (reads_fair al hr) (behind dict before w _) (fun x hx hm => fn.imp_right fun fn => by
      obtain ⟨sq, r, left⟩ := x
      obtain ⟨s, e1⟩ := reads_iff.2 ⟨l, hr, hx⟩
      have z := resolve_size hx
      have := fn sq ⟨0, s, r, left⟩ (by rw [dec, s1, ln]; exact e1) rfl (by simp only; omega)
      simp only at this; omega) (new := new) (R := R)
    refine X.trans ⟨?_, ?_⟩
    · rintro ⟨sq, r, left, lt, o, a1, a2, a3, a4, a5⟩
      exact ⟨r, a2, l, rfl, sq, left, lt, o, a1, a3, a4, by have := resolve_size a1; omega⟩
    · rintro ⟨r, a2, l', e, sq, left, lt, o, a1, a3, a4, a5⟩
      cases e; exact ⟨sq, r, left, lt, o, a1, a2, a3, a4, by have := resolve_size a1; omega⟩

theorem exec_front {w : Nat} : ∀ {s : List Seq} {l o l' o' : List (BitVec 8)}, exec w s l o = some (l', o') → o <+: o'
  | [], _, _, _, _, h => by cases h; exact List.prefix_rfl
  | q :: s, l, o, _, _, h => by
    rw [exec] at h; split at h
    · cases h
    have c : ∀ n (o : List (BitVec 8)), o <+: Seq.copy q.off n o := fun n => by
      induction n with
      | zero => exact fun _ => List.prefix_rfl
      | succ n ih => exact fun o => (List.prefix_append ..).trans (ih _)
    exact ((List.prefix_append ..).trans (c _ _)).trans (exec_front h)

theorem Fronts.adds (F : Fronts g b most k t bs lits dict before w) {r : Prev} {out : List Nat} (h : Ours g b most r (Exe.by8 b.his ++ Exe.by8 out)) :
    Adds (run t bs b.n w most (History.forBlock dict before w) lits g.prev) b.out out r := by
  obtain ⟨l, x, l', w', e, h1, h2, h3, h4⟩ := id h
  have e' := e
  simp only [Sync.Block.result, bind] at e'
  obtain ⟨d, e1, e'⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨y, e2, e'⟩ := Option.bind_eq_some_iff.1 e'
  cases e'
  obtain ⟨z, hz⟩ := exec_front e2
  have : ∃ new : Array UInt8, oc new.toList = z ++ l' := ⟨((z ++ l').map UInt8.ofBitVec).toArray, by simp [oc, List.map_map, Function.comp_def]⟩
  obtain ⟨new, hn⟩ := this
  have o : Exe.by8 out = Exe.by8 b.out ++ oc new.toList := by
    rw [← hz, List.append_assoc, List.append_assoc] at h4
    rw [hn]; exact (List.append_cancel_left h4).symm
  exact ⟨new, (F.exact new (reps r)).2 ⟨r, rfl, by rw [List.append_assoc, ← o]; exact h⟩, o⟩
theorem Fronts.fails (F : Fronts g b most k t bs lits dict before w) (h : ∀ r o, ¬ Ours g b most r o) : Fails (run t bs b.n w most (History.forBlock dict before w) lits g.prev) := by
  cases e : run t bs b.n w most (History.forBlock dict before w) lits g.prev with
  | error e => exact ⟨_, rfl⟩
  | ok x => obtain ⟨r, _, h'⟩ := (F.exact x.1 x.2).1 e; exact absurd h' (h _ _)

/-- **What our claims say of a block, upstream does.** -/
theorem agrees : Agrees := fun g b most k t bs lits dict before w F => by
  have two : ∀ {l x y}, g.decoded b.n b.lits.length = some (l, x) → exec b.window l (Exe.by8 b.lits) (Exe.by8 b.his ++ Exe.by8 b.out) = some y → b.result g = some ((l, x), y) := fun h1 h2 => by
    simp only [Sync.Block.result, h1, bind, Option.bind_some, h2]
  refine ⟨fun out left r size ⟨l, x, l', w', e, h1, h2, _, h3, h4, _⟩ => F.adds ⟨l, x, l', w', e, h1, h2, h3, h4.symm⟩,
    fun R => F.fails fun r o ⟨l, x, l', w', e, h1, _, h3, _⟩ => absurd (R l x l' w' e h1) (by omega),
    fun seqs r size ⟨x, e, h1, h2, _, h3⟩ => ⟨fun out left ⟨l, o, e2, h4, _⟩ => F.adds ⟨seqs, x, l, o, two e e2, h1, h2, h3, h4.symm⟩, fun no => F.fails fun r o ⟨l, x', l', w', e', _⟩ => ?_⟩,
    fun R => F.fails fun r o ⟨l, x, l', w', e, h1, _, h3, _⟩ => ?_⟩
  · simp only [Sync.Block.result, e, bind, Option.bind_some] at e'
    obtain ⟨y, e2, _⟩ := Option.bind_eq_some_iff.1 e'
    unfold Exe.Fails at no; rw [List.take_length, e2] at no; cases no
  · simp only [Sync.Block.result, bind] at e
    obtain ⟨d, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, _, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact absurd (R _ _ e1 h1) (by omega)

/-! `Fronts` can hold: three bytes that repeat the one before them, with a table of one code for each part. -/
private def front : In := ⟨[4], 4, 0, 62, fun | .ll => [0] | .ml => [3 * 2 ^ 32] | .off => [2 ^ 32 + 2 * 256], fun _ => 0, fun _ => 16, fun | .ll => 0 | .ml => 3 * 2 ^ 32 | .off => 2 ^ 32 + 2 * 256, ⟨1, 4, 8⟩⟩
private def code : Part → Nat | .ll => 0 | .ml => 0 | .off => 2
example : Fronts front ⟨[], [7], [], 1, 1⟩ 3 (fun p => .rle (code p)) (fun p => .rle (code p)) ⟨#[4]⟩ .empty .empty #[7] 1 where
  stream := ⟨rfl, by decide, by
    show In.Begun front 2
    unfold In.Begun
    rw [show begin' front.table (Huff.stream front.inn) front.log 2 = some (fun p => front.table p 0, 2) from congrArg some (Prod.ext (funext fun p => by cases p <;> rfl) rfl)]
    exact ⟨by decide, fun p => by cases p <;> rfl, rfl⟩⟩
  tables p := ⟨.rle, rfl, fun u hu => by obtain rfl : u = 0 := Nat.lt_one_iff.1 hu; cases p <;> rfl⟩
  lits := rfl
  hist := rfl
  window := rfl
  near := .inl rfl
example : (⟨[], [7], [], 1, 1⟩ : Sync.Block).Done front 3 [7, 7, 7, 7] [] ⟨1, 1, 4⟩ 3 := ⟨[⟨0, 3, 1⟩], _, [], _, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Huff Zstd.Written

/-- The symbol that has the weight `r` for the time `j`, counted from 0. -/
theorem nth : ∀ {ws : List Nat} {r j : Nat}, j < cnt ws r → ∃ n, n < ws.length ∧ ws.getD n 0 = r ∧ cnt (ws.take n) r = j
  | [], _, _, h => by simp [cnt] at h
  | x :: l, r, j, h => by
    by_cases e : x = r
    · subst e
      cases j with
      | zero => exact ⟨0, by simp, rfl, rfl⟩
      | succ j =>
        obtain ⟨n, h1, h2, h3⟩ := nth (ws := l) (r := x) (j := j) (by simpa [cnt] using h)
        exact ⟨n + 1, by simpa using h1, by simpa using h2, by simp only [cnt] at h3; simp [cnt, h3]⟩
    · obtain ⟨n, h1, h2, h3⟩ := nth (ws := l) (r := r) (j := j) (by simpa [cnt, List.count_cons, e] using h)
      exact ⟨n + 1, by simpa using h1, by simpa using h2, by simp only [cnt] at h3; simp [cnt, List.count_cons, e, h3]⟩
/-- The weights say what every entry is. -/
theorem entries_same {L : Nat} {ws : List Nat} {e e' : Nat → Nat} (W : Whole L ws) (h : Entries L ws e) (h' : Entries L ws e') {x : Nat} (hx : x < 2 ^ L) : e x = e' x := by
  rw [← W.sum] at hx
  obtain ⟨m, hm, h1, h2⟩ := find_block hx
  have p := Nat.two_pow_pos m
  obtain ⟨n, n1, n2, n3⟩ := nth (ws := ws) (r := m + 1) (j := (x - acc (cnt ws) m) / 2 ^ m) ((Nat.div_lt_iff_lt_mul p).2 (by omega))
  have f : first ws n = acc (cnt ws) m + (x - acc (cnt ws) m) / 2 ^ m * 2 ^ m := by unfold first; rw [n2, n3]; rfl
  have t : x = first ws n + (x - acc (cnt ws) m) % 2 ^ m := by
    have := Nat.div_add_mod (x - acc (cnt ws) m) (2 ^ m); rw [Nat.mul_comm] at this; omega
  have l : (x - acc (cnt ws) m) % 2 ^ m < 2 ^ (ws.getD n 0 - 1) := by rw [n2]; exact Nat.mod_lt _ p
  have a := h n n1 (by omega) _ l
  have b := h' n n1 (by omega) _ l
  rw [← t] at a b; rw [a, b]

theorem peek_lt (N p L : Nat) : peek N p L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
theorem pos_same {T T' : Table} (hL : T.L = T'.L) (h : ∀ x, x < 2 ^ T.L → T.entry x = T'.entry x) (N p : Nat) : ∀ k, pos T N p k = pos T' N p k
  | 0 => rfl
  | k + 1 => by simp only [pos]; rw [pos_same hL h N p k, ← hL, h _ (peek_lt ..)]
theorem decodes_same {T T' : Table} (hL : T.L = T'.L) (h : ∀ x, x < 2 ^ T.L → T.entry x = T'.entry x) {N p : Nat} {out : List Nat} (d : Decodes T N p out) : Decodes T' N p out := by
  have P := pos_same hL h N p
  refine ⟨fun i hi => ?_, by rw [← P]; exact d.2⟩
  have := d.1 i hi
  unfold sym at this ⊢
  rwa [← P, ← hL, ← h _ (peek_lt ..)]

/-- What holds of a loop that ended without an error. -/
theorem forIn_back {α β : Type} {f : α → β → DecodeResult (ForInStep β)} (P : Nat → β → Prop) : ∀ (l : List α) (k : Nat) (s s' : β),
    (∀ j (h : j < l.length) s t, P (k + j) s → f l[j] s = .ok t → ∃ s', t = .yield s' ∧ P (k + j + 1) s') → P k s → forIn l s f = .ok s' → P (k + l.length) s'
  | [], k, s, _, _, h, e => by cases e; exact h
  | a :: l, k, s, s', st, h, e => by
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e⟩ := bind_back e
    obtain ⟨s1, rfl, h1⟩ := st 0 (by simp) s t h e1
    have := forIn_back P l (k + 1) s1 s' (fun j hj s t hs ht => by
      obtain ⟨s', a, b⟩ := st (j + 1) (by simpa using hj) s t (by rwa [show k + (j + 1) = k + 1 + j by omega]) (by simpa using ht)
      exact ⟨s', a, by rwa [show k + 1 + j + 1 = k + (j + 1) + 1 by omega]⟩) h1 e
    rwa [List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega]

theorem decodeStream_back {t : Huffman.Table} {lens : List Nat} {L p n : Nat} {b : ByteArray} {k : StreamKind} {a : Array UInt8} {s : BackwardBits} (K : Like t lens L) (e : t.decodeStream ⟨b, p, k⟩ n = .ok (a, s)) :
    a.size = n ∧ Decodes ⟨L, entryOf t⟩ (stream (nums b)) p (nums ⟨a⟩) := by
  unfold Huffman.Table.decodeStream at e
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  rw [show [:n].size = n by simp [Std.Legacy.Range.size]] at e
  obtain ⟨⟨r, out⟩, e1, e⟩ := bind_back e
  have I := forIn_back (fun j (s : BackwardBits × Array UInt8) => s.1 = ⟨b, pos ⟨L, entryOf t⟩ (stream (nums b)) p j, k⟩ ∧ s.2.size = j ∧
      ∀ i, i < j → (nums ⟨s.2⟩).getD i 0 = sym ⟨L, entryOf t⟩ (stream (nums b)) p i ∧ entryOf t (peek (stream (nums b)) (pos ⟨L, entryOf t⟩ (stream (nums b)) p i) L) % 256 ≤ pos ⟨L, entryOf t⟩ (stream (nums b)) p i)
    _ 0 _ _ (fun j hj s x ⟨g1, g2, g3⟩ h => by
      simp only [Nat.zero_add] at g1 g2 g3 ⊢
      obtain ⟨r, a⟩ := s; simp only at g1 g2 g3; subst g1
      have pk := peek_eq ⟨b, pos ⟨L, entryOf t⟩ (stream (nums b)) p j, k⟩ L
      simp only at pk
      have lt : peek (stream (nums b)) (pos ⟨L, entryOf t⟩ (stream (nums b)) p j) L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
      obtain ⟨q, hq, s1, s2, s3⟩ := K.good _ lt
      have ev : entryOf t (peek (stream (nums b)) (pos ⟨L, entryOf t⟩ (stream (nums b)) p j) L) = q.numBits + 256 * q.symbol := entryOf_some hq
      have l11 := K.log.2
      simp only [K.log.1, pk, hq] at h
      rw [ite_eq_right (by simp; omega)] at h
      split at h
      · cases h
      rename_i few
      cases h
      refine ⟨_, rfl, ?_, by simp only [Array.size_push, g2], fun i hi => ?_⟩
      · simp only [BackwardBits.consume, pos, ev]; congr 1; omega
      · have nl : (nums ⟨a⟩).length = j := by rw [nums_length]; exact g2
        have np : nums ⟨a.push q.symbol.toUInt8⟩ = nums ⟨a⟩ ++ [q.symbol] := by
          simp only [nums, Array.toList_push, List.map_append, List.map_cons, List.map_nil, Nat.toUInt8, UInt8.toNat_ofNat']; congr 2; omega
        simp only [np]
        by_cases c : i < j
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact g3 i c
        · obtain rfl : i = j := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), nl, Nat.sub_self]; simp only [sym, ev]
          simp only [List.getElem?_cons_zero, Option.getD_some]; omega) ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ e1
  rw [List.length_range', Nat.zero_add] at I
  obtain ⟨i1, i2, i3⟩ := I; simp only at i1 i2 i3; subst i1
  split at e
  · cases e
  rename_i z
  cases e
  have nl : (nums ⟨out⟩).length = n := by rw [nums_length]; exact i2
  refine ⟨i2, fun i hi => i3 i (by have : i < (nums ⟨out⟩).length := hi; omega), ?_⟩
  rw [nl]; simpa [BackwardBits.isExhausted] using z

theorem stream_back {t : Huffman.Table} {lens : List Nat} {L n : Nat} {b : ByteArray} {r s : BackwardBits} {a : Array UInt8} (K : Like t lens L) (e1 : BackwardBits.fromBytes .huffman b = .ok r)
    (e2 : t.decodeStream r n = .ok (a, s)) : a.size = n ∧ (nums b).getLastD 0 ≠ 0 ∧ Decodes ⟨L, entryOf t⟩ (stream (nums b)) (start (nums b)) (nums ⟨a⟩) := by
  rw [fromBytes_eq] at e1
  split at e1
  · cases e1
  rename_i z
  cases e1
  obtain ⟨h1, h2⟩ := decodeStream_back K e2
  exact ⟨h1, z, h2⟩
theorem oneStream_iff {t : Huffman.Table} {lens : List Nat} {L n : Nat} {b : ByteArray} {a : Array UInt8} (K : Like t lens L) (W : Whole L (lens.map (weight L))) :
    oneStream t b n = .ok a ↔ a.size = n ∧ (nums b).getLastD 0 ≠ 0 ∧ Decodes ⟨L, entryOf t⟩ (stream (nums b)) (start (nums b)) (nums ⟨a⟩) := by
  constructor
  · intro e
    obtain ⟨r, e1, e⟩ := bind_back e
    obtain ⟨⟨a', s⟩, e2, e⟩ := bind_back e
    cases e
    exact stream_back K e1 e2
  · rintro ⟨h1, h2, h3⟩
    have nl : (nums ⟨a⟩).length = n := by rw [nums_length]; exact h1
    obtain ⟨r, a', s, g1, g2, g3⟩ := stream_ok (out := nums ⟨a⟩) K h2 fun T R => decodes_same (T := ⟨L, entryOf t⟩) R.1.symm (fun x hx => entries_same W K.reads.2 R.2 hx) h3
    rw [nl] at g2
    obtain rfl : a' = a := Array.toList_inj.1 ((List.map_inj_right fun _ _ h => UInt8.toNat_inj.1 h).1 g3)
    exact (then_ok g1).trans ((then_ok g2).trans rfl)

theorem readLE_back {c c' : Cursor} {v : Nat} (h : c.readUIntLE 2 = .ok (v, c')) : ∃ x y t, left c = x :: y :: t ∧ v = x + 256 * y ∧ left c' = t := by
  unfold Cursor.readUIntLE Cursor.readBytes at h
  rw [remaining_eq] at h
  split at h
  · cases h
  rename_i c1 c2 h'
  split at h'
  · cases h'
  rename_i l
  cases h'
  cases h
  generalize hl : left c = z at l
  rcases z with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at l
  · simp at l
  refine ⟨x, y, t, rfl, ?_, ?_⟩
  · rw [← Array.foldl_toList, Array.toList_reverse, fold_le, show (c.bytes.extract c.pos (c.pos + 2)).data.toList.map _ = nums (c.bytes.extract c.pos (c.pos + 2)) from rfl, nums_extract,
      show (nums c.bytes).drop c.pos = _ from hl, show c.pos + 2 - c.pos = 2 by omega]
    simp [stream]
  · unfold left at hl ⊢; simp only; rw [← List.drop_drop, hl]; rfl

theorem streams_back {t : Huffman.Table} {lens : List Nat} {L n : Nat} {b : ByteArray} {a : Array UInt8} (K : Like t lens L) (e : Literals.decode4Streams t b n = .ok a) :
    a.size = n ∧ 6 ≤ n ∧ Decodes4 ⟨L, entryOf t⟩ (nums b) (nums ⟨a⟩) := by
  unfold Literals.decode4Streams at e
  split at e
  · cases e
  rename_i h6
  unfold Literals.minFourStreamRegeneratedSize at h6
  obtain ⟨⟨v1, c1⟩, e1, e⟩ := bind_back e
  obtain ⟨⟨v2, c2⟩, e2, e⟩ := bind_back e
  obtain ⟨⟨v3, c3⟩, e3, e⟩ := bind_back e
  simp only at e1 e2 e3 e
  obtain ⟨a0, a1, t1, l1, rfl, r1⟩ := readLE_back e1
  obtain ⟨a2, a3, t2, l2, rfl, r2⟩ := readLE_back e2
  obtain ⟨a4, a5, rest, l3, rfl, r3⟩ := readLE_back e3
  have hr : nums b = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by rw [l3] at r2; subst r2; rw [l2] at r1; subst r1; exact l1
  have len := nums_length b
  split at e
  · cases e
  rename_i tot
  have f1 : from4 (nums b) 1 = 6 + (a0 + 256 * a1) := by rw [hr]; rfl
  have f2 : from4 (nums b) 2 = 6 + (a0 + 256 * a1) + (a2 + 256 * a3) := by rw [hr]; rfl
  have f3 : from4 (nums b) 3 = 6 + (a0 + 256 * a1) + (a2 + 256 * a3) + (a4 + 256 * a5) := by rw [hr]; rfl
  simp only [List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil] at e
  obtain ⟨⟨out, off⟩, e4, e⟩ := bind_back e
  cases e
  have q : (n + 3) / 4 = every n := rfl
  simp only [q] at e4
  obtain ⟨x1, g1, e4⟩ := bind_back e4
  obtain ⟨u1, p1, h1⟩ := bind_back g1
  obtain ⟨⟨o1, s1⟩, k1, h1⟩ := bind_back h1
  cases h1
  obtain ⟨x2, g2, e4⟩ := bind_back e4
  obtain ⟨u2, p2, h2⟩ := bind_back g2
  obtain ⟨⟨o2, s2⟩, k2, h2⟩ := bind_back h2
  cases h2
  obtain ⟨x3, g3, e4⟩ := bind_back e4
  obtain ⟨u3, p3, h3⟩ := bind_back g3
  obtain ⟨⟨o3, s3⟩, k3, h3⟩ := bind_back h3
  cases h3
  obtain ⟨x4, g4, e4⟩ := bind_back e4
  obtain ⟨u4, p4, h4⟩ := bind_back g4
  obtain ⟨⟨o4, s4⟩, k4, h4⟩ := bind_back h4
  cases h4
  cases e4
  simp only at p1 p2 p3 p4 k1 k2 k3 k4
  clear g1 g2 g3 g4
  have z1 := stream_back K p1 k1
  have z2 := stream_back K p2 k2
  have z3 := stream_back K p3 k3
  have z4 := stream_back K p4 k4
  have pe : ∀ i o z, from4 (nums b) i = 6 + o → (if i < 3 then from4 (nums b) (i + 1) else (nums b).length) = 6 + o + z → 6 + o + z ≤ (nums b).length → nums ((b.extract 6 b.size).extract o (o + z)) = part (nums b) i := by
    intro i o z e1 e2 e3
    unfold Huff.part; rw [e2, e1, nums_extract, nums_extract, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_left (by omega)]
  have ev : 3 * every n ≤ n ∧ n ≤ 4 * every n := by unfold every; omega
  have sz : (#[] ++ o1 ++ o2 ++ o3 ++ o4 : Array UInt8).size = n := by simp only [Array.size_append, List.size_toArray, List.length_nil]; omega
  have nn : nums ⟨#[] ++ o1 ++ o2 ++ o3 ++ o4⟩ = nums ⟨o1⟩ ++ nums ⟨o2⟩ ++ nums ⟨o3⟩ ++ nums ⟨o4⟩ := by simp only [nums_append]; rfl
  have nz : (nums ⟨#[] ++ o1 ++ o2 ++ o3 ++ o4⟩).length = n := by rw [nums_length]; exact sz
  have w1 : (nums ⟨o1⟩).length = every n := by rw [nums_length]; exact z1.1
  have w2 : (nums ⟨o2⟩).length = every n := by rw [nums_length]; exact z2.1
  have w3 : (nums ⟨o3⟩).length = every n := by rw [nums_length]; exact z3.1
  have w4 : (nums ⟨o4⟩).length = n - 3 * every n := by rw [nums_length]; exact z4.1
  show (#[] ++ o1 ++ o2 ++ o3 ++ o4 : Array UInt8).size = n ∧ 6 ≤ n ∧ Decodes4 _ (nums b) (nums ⟨#[] ++ o1 ++ o2 ++ o3 ++ o4⟩)
  refine ⟨sz, by omega, ⟨by omega, by rw [nz]; exact ev.1⟩, fun i hi => ?_⟩
  unfold slot; rw [nz, nn]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · rw [pe 0 0 _ rfl (by rw [ite_eq_left (by decide), f1]) (by omega)] at z1
    have : ((nums ⟨o1⟩ ++ nums ⟨o2⟩ ++ nums ⟨o3⟩ ++ nums ⟨o4⟩).drop (every n * 0)).take (every n) = nums ⟨o1⟩ := by
      rw [Nat.mul_zero, List.drop_zero, List.append_assoc, List.append_assoc, List.take_left' w1]
    rw [this]; exact z1.2
  · rw [pe 1 _ _ (by rw [f1]; omega) (by rw [ite_eq_left (by decide), f2]; omega) (by omega)] at z2
    have : ((nums ⟨o1⟩ ++ nums ⟨o2⟩ ++ nums ⟨o3⟩ ++ nums ⟨o4⟩).drop (every n * 1)).take (every n) = nums ⟨o2⟩ := by
      rw [List.append_assoc, List.append_assoc, List.drop_left' (by omega), List.take_left' w2]
    rw [this]; exact z2.2
  · rw [pe 2 _ _ (by rw [f2]; omega) (by rw [ite_eq_left (by decide), f3]; omega) (by omega)] at z3
    have : ((nums ⟨o1⟩ ++ nums ⟨o2⟩ ++ nums ⟨o3⟩ ++ nums ⟨o4⟩).drop (every n * 2)).take (every n) = nums ⟨o3⟩ := by
      rw [List.append_assoc, List.drop_left' (by rw [List.length_append]; omega), List.take_left' w3]
    rw [this]; exact z3.2
  · rw [pe 3 _ _ (by rw [f3]; omega) (by rw [ite_eq_right (by decide)]; omega) (by omega)] at z4
    have : ((nums ⟨o1⟩ ++ nums ⟨o2⟩ ++ nums ⟨o3⟩ ++ nums ⟨o4⟩).drop (every n * 3)).take (every n) = nums ⟨o4⟩ := by
      rw [List.drop_left' (by simp only [List.length_append]; omega), List.take_of_length_le (by omega)]
    rw [this]; exact z4.2

theorem decodes4_same {T T' : Table} (hL : T.L = T'.L) (h : ∀ x, x < 2 ^ T.L → T.entry x = T'.entry x) {src out : List Nat} (d : Decodes4 T src out) : Decodes4 T' src out :=
  ⟨d.sizes, fun i hi => ⟨(d.streams i hi).1, decodes_same hL h (d.streams i hi).2⟩⟩

/-- **What our claims say of Huffman streams, upstream does.** -/
theorem decompresses : Decompresses := fun T t ⟨ws, W, C, n256, E, B⟩ bs n a => by
  obtain ⟨t', B', K⟩ := huffman W C n256
  cases B.symm.trans B'
  have W' : Whole T.L ((ws.map (Written.length T.L)).map (weight T.L)) := by rw [weights_back W.low]; exact W
  have E' := K.reads.2
  rw [weights_back W.low] at E'
  have S : ∀ x, x < 2 ^ T.L → T.entry x = entryOf t x := fun x hx => entries_same W E E' hx
  refine ⟨(oneStream_iff K W').trans ?_, ?_⟩
  · exact and_congr_right fun _ => and_congr_right fun _ => ⟨decodes_same (T := ⟨T.L, entryOf t⟩) (T' := T) rfl fun x hx => (S x hx).symm, decodes_same (T := T) (T' := ⟨T.L, entryOf t⟩) rfl S⟩
  · constructor
    · intro e
      obtain ⟨h1, h2, h3⟩ := streams_back K e
      exact ⟨h1, h2, decodes4_same (T := ⟨T.L, entryOf t⟩) (T' := T) rfl (fun x hx => (S x hx).symm) h3⟩
    · rintro ⟨h1, h2, h3⟩
      have nl : (nums ⟨a⟩).length = n := by rw [nums_length]; exact h1
      obtain ⟨a', g1, g2⟩ := streams_ok (out := nums ⟨a⟩) K (by omega) fun T' R => decodes4_same (T := T) R.1.symm (fun x hx => entries_same W' (by rw [weights_back W.low]; exact E) R.2 hx) h3
      obtain rfl : a' = a := Array.toList_inj.1 ((List.map_inj_right fun _ _ h => UInt8.toNat_inj.1 h).1 g2)
      rw [nl] at g1; exact g1

/-! ### In front of the sequences -/
theorem fronted : Fronted := by
  intro b inn s t prev w out hist cap k T most B S K D
  obtain ⟨b1, -, -, -, b5, b6⟩ := B
  obtain ⟨s1, s2, -⟩ := S
  have e : (decgo.inp t).inn = inn.data.toList.map (·.toNat) := by show ((t.br.getD default).«in».data.toList.map _) = _; rw [s2, b1]
  refine ⟨⟨e, by rw [e]; exact b6, ?_⟩, K, rfl, ?_, rfl, ?_⟩
  · rw [e, ← b5]; exact s1
  · show (if t.dict.data.size = 0 then _ else _) ++ _ = _
    by_cases h : t.dict.data.size = 0
    · have : t.dict.data = #[] := Array.eq_empty_of_size_eq_zero h
      simp [nums, this]
    · rw [ite_eq_right h]; simp [nums, (D h).1]
  · by_cases h : t.dict.data.size = 0
    · exact .inl h
    · refine .inr fun l x _ _ q => ?_
      have := D h
      have : (hist.data ++ t.out.data).size = t.out.data.size := by simp [this.1]
      omega
end Zstd.Upstream
