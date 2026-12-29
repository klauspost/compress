import Bridge.UpstreamBlock
import Bridge.DictFacts
/-! Upstream reads whole blocks, frames and files, with a dictionary or without: `decoded`. -/
namespace Zstd.Upstream
open Zstd.Bits Zstd.Written Zstd.Seq Zstd.Dec

/-- Numbers as bytes. -/
def ofNums (l : List Nat) : ByteArray := ⟨(l.map (·.toUInt8)).toArray⟩
theorem nums_of {l : List Nat} (h : ∀ v ∈ l, v < 256) : nums (ofNums l) = l := by
  unfold nums ofNums; simp only [List.map_map]
  refine (List.map_congr_left fun w hw => ?_).trans (List.map_id _)
  have := h w hw
  simp only [Function.comp_apply, id, Nat.toUInt8, UInt8.toNat_ofNat']; omega
theorem nums_inj {a b : ByteArray} (h : nums a = nums b) : a = b := by
  unfold nums at h
  have := (List.map_inj_right fun _ _ h => UInt8.toNat_inj.1 h).1 h
  cases a; cases b; congr; exact Array.toList_inj.1 this

/-- Between two blocks, upstream is where our decoder is: `dict` is the content of the dictionary, and `out` what the frame has made. -/
structure Where (a : At) (window : Nat) (dict : ByteArray) (out : Array UInt8) (ctx : Block.Ctx) : Prop where
  cfg : ctx.cfg = strictestConfig
  window : ctx.windowSize = window
  tree : Held a.keeps.tree ctx.huffmanTable
  tables : Has a.keeps.tables ctx.seqTables
  reps : ctx.reps = reps a.prev
  hist : a.hist = nums dict ++ nums ⟨out⟩
  good : a.keeps.Good

theorem top_ok {last : Bool} {ty n : Nat} {c : Cursor} {t : List Nat} (h : left c = top last ty n ++ t) (hty : ty < 3) (hn : n ≤ 2 ^ 17) :
    ∃ v c', c.readUIntLE 3 = .ok (v, c') ∧ left c' = t ∧ (bitField v 0 1 == 1) = last ∧ bitField v 1 2 = ty ∧ bitField v 3 21 = n ∧ c'.bytes = c.bytes := by
  have ft : last.toNat < 2 := last.toNat_lt
  obtain ⟨r1, r2⟩ := readLE_ok (n := 3) (v := last.toNat + 2 * ty + 8 * n) h (by omega)
  refine ⟨_, _, r1, r2, ?_, by rw [field_eq]; omega, by rw [field_eq]; omega, rfl⟩
  rw [field_eq, show (last.toNat + 2 * ty + 8 * n) / 2 ^ 0 % 2 ^ 1 = last.toNat by omega]; cases last <;> rfl
theorem top_length {last : Bool} {ty n : Nat} : (top last ty n).length = 3 := le_length _ _

variable {window : Nat} {dict : ByteArray} {out : Array UInt8} {ctx : Block.Ctx} {a : At}
/-- **Upstream decodes a block as ours.** -/
theorem block_ok {last : Bool} {k : Keeps} {x lits org t : List Nat} {l : List Num} {r : Prev} {c : Cursor} (B : Written.Block last a.keeps k x l lits) (w : Written.Within (min window (2 ^ 17)) x l lits)
    (M : Makes (reach window dict.size (a.hist.length + org.length - dict.size)) a.hist a.prev l lits org r) (ho : ∀ v ∈ org, v < 256) (W : Where a window dict out ctx) (h : left c = x ++ t) :
    ∃ made c' ctx', Zstd.Block.decodeBlock (min window Zstd.Block.maxBlockSize) ctx (History.forBlock dict out ctx.windowSize) c = .ok (last, made, c', ctx') ∧ left c' = t ∧ c'.bytes = c.bytes ∧ nums ⟨made⟩ = org ∧
      Where ⟨k, r, a.hist ++ org⟩ window dict (out ++ made) ctx' := by
  have xb : ∀ v ∈ x, v < 256 := fun v hv => nums_lt c.bytes v (List.mem_of_mem_drop (i := c.pos) (by rw [show (nums c.bytes).drop c.pos = _ from h]; exact List.mem_append_left _ hv))
  have mb : min window Zstd.Block.maxBlockSize = min window (2 ^ 17) := rfl
  have good := B.good W.good
  have grow : ∀ m : Array UInt8, nums ⟨m⟩ = org → a.hist ++ org = nums dict ++ nums ⟨out ++ m⟩ := fun m e => by rw [nums_append, e, W.hist, List.append_assoc]
  obtain ⟨w1, w2⟩ := w
  cases B with
  | raw hl =>
    have e := M.none (fun v hv => xb v (List.mem_append_right _ hv)) ho
    subst e
    obtain ⟨-, rfl⟩ := makes_one (l' := []) (fun _ _ _ _ h h' => by rw [h] at h'; exact Option.some.inj h') ho ho M makes_nil
    rw [List.append_assoc] at h
    obtain ⟨q, c1, r1, r2, r3, r4, r5, r6⟩ := top_ok h (by decide) hl
    obtain ⟨y, y1, y2, y3⟩ := readBytes_ok (n := lits.length) r2 rfl
    refine ⟨y.data, _, ctx, ?_, y3, r6, y1, W.cfg, W.window, W.tree, W.tables, W.reps, grow _ y1, good⟩
    simp only [List.length_append, top_length] at w2
    have p : Zstd.Block.parseBlock (min window (2 ^ 17)) c = .ok (⟨last, .raw, lits.length, y⟩, { c1 with pos := c1.pos + lits.length }) := by
      unfold Zstd.Block.parseBlock
      refine (then_ok r1).trans ?_
      simp only [r3, r4, r5]
      show (if lits.length > min window (2 ^ 17) then _ else _) = _
      rw [ite_eq_right (by omega)]
      exact (then_ok y2).trans rfl
    unfold Zstd.Block.decodeBlock; rw [mb]
    refine (then_ok p).trans ?_
    rfl
  | @rle v n h0 hn =>
    have e := M.none (fun v' hv => xb v' (List.mem_append_right _ (by rw [(List.mem_replicate.1 hv).2]; exact List.mem_singleton_self _))) ho
    subst e
    obtain ⟨-, rfl⟩ := makes_one (l' := []) (fun _ _ _ _ h h' => by rw [h] at h'; exact Option.some.inj h') ho ho M makes_nil
    rw [List.append_assoc] at h
    obtain ⟨q, c1, r1, r2, r3, r4, r5, r6⟩ := top_ok h (by decide) hn
    obtain ⟨y, y1, y2, y3⟩ := readByte_ok r2
    have made : nums ⟨Array.replicate n y⟩ = List.replicate n v := by simp [nums, y1]
    refine ⟨Array.replicate n y, _, ctx, ?_, y3, r6, made, W.cfg, W.window, W.tree, W.tables, W.reps, grow _ made, good⟩
    simp only [List.length_replicate, List.map_nil, List.sum_nil] at w1
    have p : Zstd.Block.parseBlock (min window (2 ^ 17)) c = .ok (⟨last, .rle, n, ⟨#[y]⟩⟩, { c1 with pos := c1.pos + 1 }) := by
      unfold Zstd.Block.parseBlock
      refine (then_ok r1).trans ?_
      simp only [r3, r4, r5]
      show (if (decide (n > min window (2 ^ 17)) || min window (2 ^ 17) == 0) = true then _ else _) = _
      rw [ite_eq_right (by simp; omega)]
      exact (then_ok y2).trans rfl
    unfold Zstd.Block.decodeBlock; rw [mb]
    refine (then_ok p).trans ?_
    rfl
  | @compressed k xa xb' _ _ hl L S =>
    rw [List.append_assoc] at h
    obtain ⟨q, c1, r1, r2, r3, r4, r5, r6⟩ := top_ok h (by decide) hl
    obtain ⟨y, y1, y2, y3⟩ := readBytes_ok (n := (xa ++ xb').length) r2 rfl
    obtain ⟨m, t1, m1, m2, m3⟩ := literals_ok L y1 W.tree
    have sb : nums (y.extract xa.length y.size) = xb' := by
      rw [nums_extract, y1, List.drop_left]; exact List.take_of_length_le (by rw [← nums_length, y1, List.length_append]; omega)
    have M0 := M
    obtain ⟨sq, lf, lt, o, res, ex, fin⟩ := M
    obtain ⟨l', t2, s1, s2, s3, s4⟩ := section_ok W.good.tables S sb W.tables res
    have M' : Makes (reach window dict.size (a.hist.length + org.length - dict.size)) a.hist a.prev l' lits org r := ⟨sq, lf, lt, o, s4, ex, fin⟩
    have sz := M0.sizes.1
    have io := nums_of ho
    have os : (ofNums org).size = org.length := by rw [← nums_length, io]
    have hl : a.hist.length = dict.size + out.size := by rw [W.hist, List.length_append, nums_length, nums_length]; rfl
    have all : nums ⟨(dict.data.toList ++ out.toList).toArray⟩ = a.hist := by rw [W.hist]; simp [nums]
    have run := makes_ok (w := window) (lim := min window (2 ^ 17)) (dict := dict.size) (made := out.size) (all := ⟨(dict.data.toList ++ out.toList).toArray⟩) (org := ofNums org) (lits := ⟨m⟩) (l := l') (prev := a.prev) (r := r)
      (behind dict out window _) (by omega) s3 (by rw [all, io, m2, os]; rwa [show a.hist.length + org.length - dict.size = out.size + org.length by omega] at M')
    refine ⟨(ofNums org).data, _, { ctx with huffmanTable := t1, seqTables := t2, reps := reps r }, ?_, y3, r6, io, W.cfg, W.window, m3, s2, rfl, grow _ io, good⟩
    simp only [List.length_append, top_length] at w2
    have p : Zstd.Block.parseBlock (min window (2 ^ 17)) c = .ok (⟨last, .compressed, (xa ++ xb').length, y⟩, { c1 with pos := c1.pos + (xa ++ xb').length }) := by
      unfold Zstd.Block.parseBlock
      refine (then_ok r1).trans ?_
      simp only [r3, r4, r5]
      show (if (xa ++ xb').length > min window (2 ^ 17) then _ else _) = _
      rw [ite_eq_right (by rw [List.length_append]; omega)]
      exact (then_ok y2).trans rfl
    unfold Zstd.Block.decodeBlock; rw [mb]
    refine (then_ok p).trans ?_
    have dec : Zstd.Block.decodeCompressedBlock ctx (History.forBlock dict out ctx.windowSize) y = .ok ((ofNums org).data, { ctx with huffmanTable := t1, seqTables := t2, reps := reps r }) := by
      unfold Zstd.Block.decodeCompressedBlock
      refine (then_ok m1).trans ((then_ok s1).trans ?_)
      rw [W.cfg, W.window, W.reps]
      exact (then_ok run).trans rfl
    refine (then_ok (a := ((ofNums org).data, { ctx with huffmanTable := t1, seqTables := t2, reps := reps r })) ?_).trans rfl
    unfold Zstd.Block.executeBlock
    show (do let r ← Zstd.Block.decodeCompressedBlock ctx (History.forBlock dict out ctx.windowSize) y; _) = _
    refine (then_ok dec).trans ?_
    exact ite_eq_right (show ¬ (ofNums org).size > min window (2 ^ 17) by omega)
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Written Zstd.Seq Zstd.Dec

theorem steps_prefix {w d : Nat} {last : Bool} {a b : At} {x : List Nat} (s : Steps w d last a x b) : ∃ o, b.hist = a.hist ++ o := by
  induction s with
  | one _ _ _ => exact ⟨_, rfl⟩
  | more _ _ i j => obtain ⟨o, h⟩ := i; obtain ⟨o', h'⟩ := j; exact ⟨o ++ o', by rw [h', h, List.append_assoc]⟩

abbrev BlockRun := Option (Array UInt8 × Cursor × Block.Ctx) × Block.Ctx × Array UInt8 × Cursor
/-- **Upstream goes through the blocks as ours.** -/
theorem steps_ok {window : Nat} {dict : ByteArray} {f : Nat → BlockRun → DecodeResult (ForInStep BlockRun)}
    (hf : ∀ i ctx out c last made c' ctx', Zstd.Block.decodeBlock (min window Zstd.Block.maxBlockSize) ctx (History.forBlock dict out ctx.windowSize) c = .ok (last, made, c', ctx') →
      f i (none, ctx, out, c) = .ok (if last = true then .done (some (out ++ made, c', ctx'), ctx', out ++ made, c') else .yield (none, ctx', out ++ made, c')))
    {last : Bool} {a b : At} {x : List Nat} (s : Steps window dict.size last a x b) : ∀ {ctx : Block.Ctx} {out : Array UInt8} {c : Cursor} {t : List Nat}, Where a window dict out ctx → left c = x ++ t → (∀ v ∈ b.hist, v < 256) →
    ∃ ctx' out' c' k, Where b window dict out' ctx' ∧ left c' = t ∧ c'.bytes = c.bytes ∧ k ≤ x.length ∧ ∀ m i, k ≤ m →
      forIn (List.range' i m) ((none, ctx, out, c) : BlockRun) f = if last = true then .ok (some (out', c', ctx'), ctx', out', c') else forIn (List.range' (i + k) (m - k)) ((none, ctx', out', c') : BlockRun) f := by
  induction s with
  | @one last a k x l lits org r B w M =>
    intro ctx out c t W h hb
    obtain ⟨made, c', ctx', d1, d2, d3, d4, d5⟩ := block_ok B w M (fun v hv => hb v (List.mem_append_right _ hv)) W h
    refine ⟨ctx', out ++ made, c', 1, d5, d2, d3, ?_, fun m i hm => ?_⟩
    · cases B <;> simp only [List.length_append, top_length] <;> omega
    · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [List.range'_succ, List.forIn_cons]
      refine (then_ok (hf i _ _ _ _ _ _ _ d1)).trans ?_
      cases last <;> rfl
  | @more last a b b' x y s1 s2 i1 i2 =>
    intro ctx out c t W h hb
    obtain ⟨o, ho⟩ := steps_prefix s2
    rw [List.append_assoc] at h
    obtain ⟨ctx1, out1, c1, k1, w1, l1, e1, b1, r1⟩ := i1 W h fun v hv => hb v (by rw [ho]; exact List.mem_append_left _ hv)
    obtain ⟨ctx2, out2, c2, k2, w2, l2, e2, b2, r2⟩ := i2 w1 l1 hb
    refine ⟨ctx2, out2, c2, k1 + k2, w2, l2, e2.trans e1, by rw [List.length_append]; omega, fun m i hm => ?_⟩
    rw [r1 m i (by omega), ite_eq_right (by decide), r2 (m - k1) (i + k1) (by omega), Nat.add_assoc, Nat.sub_sub]

theorem blocks_ok {window : Nat} {dict : ByteArray} {a b : At} {x t : List Nat} {ctx : Block.Ctx} {c : Cursor} (s : Steps window dict.size true a x b) (W : Where a window dict #[] ctx) (h : left c = x ++ t) (hb : ∀ v ∈ b.hist, v < 256) :
    ∃ out c' ctx', Zstd.Frame.decodeBlocks (min window Zstd.Block.maxBlockSize) dict ctx #[] c = .ok (out, c', ctx') ∧ b.hist = nums dict ++ nums ⟨out⟩ ∧ left c' = t ∧ c'.bytes = c.bytes := by
  have st := steps_ok (f := ?f) (dict := dict) ?_ s W h hb
  · obtain ⟨ctx', out', c', k, w, l, e, hk, r⟩ := st
    refine ⟨out', c', ctx', ?_, w.hist, l, e⟩
    unfold Zstd.Frame.decodeBlocks
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    have sz : [:c.bytes.size + 1].size = c.bytes.size + 1 := by simp [Std.Legacy.Range.size]
    rw [sz]
    have lx : x.length ≤ c.bytes.size := by
      have := congrArg List.length h; rw [left, List.length_drop, nums_length, List.length_append] at this; omega
    refine (then_ok ((r (c.bytes.size + 1) 0 (by omega)).trans (ite_eq_left rfl))).trans rfl
  · intro i ctx out c last made c' ctx' d
    refine (then_ok d).trans ?_
    cases last <;> rfl

/-! ### The header -/
theorem id_ok {d id : Nat} {i t : List Nat} {c : Cursor} (D : DictId d id i) (h : left c = i ++ t) :
    ∃ c', c.readUIntLE (match d with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4) = .ok (id, c') ∧ left c' = t ∧ c'.bytes = c.bytes ∧ d < 4 := by
  cases D with
  | none => obtain ⟨a, b⟩ := readLE_ok (n := 0) (v := 0) h (by decide); exact ⟨_, a, b, rfl, by decide⟩
  | one _ q => obtain ⟨a, b⟩ := readLE_ok h (by omega); exact ⟨_, a, b, rfl, by decide⟩
  | two _ q => obtain ⟨a, b⟩ := readLE_ok h (by omega); exact ⟨_, a, b, rfl, by decide⟩
  | four _ q => obtain ⟨a, b⟩ := readLE_ok h (by omega); exact ⟨_, a, b, rfl, by decide⟩

/-- Behind the window: the rest of the header. -/
theorem fields_ok {single : Bool} {f d id : Nat} {size : Option Nat} {i s t : List Nat} {c : Cursor} (D : DictId d id i) (S : ContentSize single f size s) (h : left c = i ++ (s ++ t)) (hn : ∀ n, size = some n → n < 2 ^ 64 - 2) :
    ∃ c1 c' len st, c.readUIntLE (match d with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4) = .ok (id, c1) ∧ (match f with | 0 => if single = true then 1 else 0 | 1 => 2 | 2 => 4 | _ => 8) = len ∧ c1.readUIntLE len = .ok (st, c') ∧ left c' = t ∧ c'.bytes = c.bytes ∧ f < 4 ∧
      (len = 0 ∧ size = none ∧ single = false ∨ len ≠ 0 ∧ size = some (if (len == 2) = true then st + 256 else st) ∧ ¬ (len == 8 && decide ((if (len == 2) = true then st + 256 else st) ≥ 2 ^ 64 - 2)) = true) := by
  obtain ⟨c1, a1, a2, a3, -⟩ := id_ok D h
  cases S with
  | none q => subst q; obtain ⟨b1, b2⟩ := readLE_ok (n := 0) (v := 0) a2 (by decide); exact ⟨_, _, 0, 0, a1, rfl, b1, b2, a3, by decide, .inl ⟨rfl, rfl, rfl⟩⟩
  | one q l => subst q; obtain ⟨b1, b2⟩ := readLE_ok a2 (by omega); exact ⟨_, _, 1, _, a1, rfl, b1, b2, a3, by decide, .inr ⟨by decide, rfl, by simp⟩⟩
  | two l => obtain ⟨b1, b2⟩ := readLE_ok a2 (by omega); exact ⟨_, _, 2, _, a1, rfl, b1, b2, a3, by decide, .inr ⟨by decide, rfl, by simp⟩⟩
  | four l => obtain ⟨b1, b2⟩ := readLE_ok a2 (by omega); exact ⟨_, _, 4, _, a1, rfl, b1, b2, a3, by decide, .inr ⟨by decide, rfl, by simp⟩⟩
  | eight l =>
    obtain ⟨b1, b2⟩ := readLE_ok a2 (by omega)
    have := hn _ rfl
    exact ⟨_, _, 8, _, a1, rfl, b1, b2, a3, by decide, .inr ⟨by decide, rfl, by simp; omega⟩⟩

/-- **Upstream reads the header as ours**, if the window is below 4 GiB and the size is none of the two that it keeps for itself. -/
theorem head_ok {h : Head} {out t : List Nat} {c : Cursor} (H : Heads h (le 4 0xFD2FB528 ++ out)) (e : left c = out ++ t) (hw : h.window < 2 ^ 32 ∨ (left c).getD 0 0 / 32 % 2 = 1) (hn : ∀ n, h.size = some n → n < 2 ^ 64 - 2) :
    ∃ log c', Zstd.Frame.parseHeader none c = .ok (⟨h.window, log, h.id, h.size, h.sum⟩, c') ∧ left c' = t ∧ c'.bytes = c.bytes := by
  obtain ⟨single, f, d, w, i, s, hW, hD, hS, hO⟩ := H
  simp only [List.append_assoc] at hO
  have hO := List.append_cancel_left hO
  subst hO
  rw [e] at hw
  obtain ⟨win, size, id, sum⟩ := h
  change WindowSize single size win w at hW; change DictId d id i at hD; change ContentSize single f size s at hS; change win < 2 ^ 32 ∨ _ at hw; change ∀ n, size = some n → n < 2 ^ 64 - 2 at hn
  have fs := sum.toNat_lt
  suffices g : ∃ log c', Zstd.Frame.parseHeaderFields c = .ok (⟨win, log, id, size, sum⟩, c') ∧ (∀ l, log = some l → l ≤ 31) ∧ left c' = t ∧ c'.bytes = c.bytes by
    obtain ⟨log, c', g1, g2, g3⟩ := g
    refine ⟨log, c', ?_, g3⟩
    unfold Zstd.Frame.parseHeader
    refine (then_ok g1).trans ?_
    cases log with
    | none => rfl
    | some l => simp only; rw [ite_eq_right (by have := g2 l rfl; unfold maxWindowLog; omega)]; rfl
  obtain ⟨x, x1, x2, x3⟩ := readByte_ok (c := c) e
  cases hW with
  | @single n =>
    have x3 := x3.trans (show _ = i ++ (s ++ t) by simp)
    obtain ⟨c1, c', len, st, r1, r2, r3, r4, r5, f4, alt⟩ := fields_ok hD hS x3 hn
    have d4 := (id_ok hD x3).choose_spec.2.2.2
    refine ⟨none, c', ?_, nofun, r4, r5⟩
    unfold Zstd.Frame.parseHeaderFields
    refine (then_ok x2).trans ?_
    simp only [x1, field_eq, Bool.toNat_true]
    rw [show (64 * f + 32 * 1 + 4 * sum.toNat + d) / 2 ^ 3 % 2 ^ 1 = 0 by omega, show (64 * f + 32 * 1 + 4 * sum.toNat + d) / 2 ^ 5 % 2 ^ 1 = 1 by omega, show (64 * f + 32 * 1 + 4 * sum.toNat + d) / 2 ^ 2 % 2 ^ 1 = sum.toNat by omega,
      show (64 * f + 32 * 1 + 4 * sum.toNat + d) / 2 ^ 0 % 2 ^ 2 = d by omega, show (64 * f + 32 * 1 + 4 * sum.toNat + d) / 2 ^ 6 % 2 ^ 2 = f by omega]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine (then_ok r1).trans ?_
    obtain rfl | rfl | rfl | rfl : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    all_goals
      subst r2
      refine (then_ok r3).trans ?_
      rcases alt with ⟨-, q, -⟩ | ⟨n0, q, u⟩
      · cases q
      · injection q with q
        refine (ite_eq_right (by decide)).trans ((ite_eq_right u).trans ?_)
        rw [q]; cases sum <;> rfl
  | @window _ ex m he hm =>
    obtain ⟨y, y1, y2, y3⟩ := readByte_ok x3
    have y3 := y3.trans (show _ = i ++ (s ++ t) by simp)
    obtain ⟨c1, c', len, st, r1, r2, r3, r4, r5, f4, alt⟩ := fields_ok hD hS y3 hn
    have d4 := (id_ok hD y3).choose_spec.2.2.2
    have d4' : d < 4 := by cases hD <;> decide
    have hw := hw.resolve_right (by simp only [List.cons_append, List.nil_append, List.append_assoc, List.getD_cons_zero, Bool.toNat_false]; omega)
    have log31 : 10 + ex ≤ 31 := by
      apply Nat.le_of_not_lt; intro q
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 32 ≤ 10 + ex by omega)
      omega
    refine ⟨some (10 + ex), c', ?_, fun l h => by cases h; exact log31, r4, r5⟩
    unfold Zstd.Frame.parseHeaderFields
    refine (then_ok x2).trans ?_
    simp only [x1, field_eq, Bool.toNat_false]
    rw [show (64 * f + 32 * 0 + 4 * sum.toNat + d) / 2 ^ 3 % 2 ^ 1 = 0 by omega, show (64 * f + 32 * 0 + 4 * sum.toNat + d) / 2 ^ 5 % 2 ^ 1 = 0 by omega, show (64 * f + 32 * 0 + 4 * sum.toNat + d) / 2 ^ 2 % 2 ^ 1 = sum.toNat by omega,
      show (64 * f + 32 * 0 + 4 * sum.toNat + d) / 2 ^ 0 % 2 ^ 2 = d by omega, show (64 * f + 32 * 0 + 4 * sum.toNat + d) / 2 ^ 6 % 2 ^ 2 = f by omega]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine (then_ok y2).trans ?_
    simp only [y1, field_eq]
    rw [show (8 * ex + m) / 2 ^ 3 % 2 ^ 5 = ex by omega, show (8 * ex + m) / 2 ^ 0 % 2 ^ 3 = m by omega]
    refine (then_ok r1).trans ?_
    obtain rfl | rfl | rfl | rfl : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    all_goals
      subst r2
      refine (then_ok r3).trans ?_
      rcases alt with ⟨n0, q, -⟩ | ⟨n0, q, u⟩
      · first
        | exact absurd n0 (by decide)
        | subst q; cases sum <;> rfl
      · first
        | exact absurd rfl n0
        | refine (ite_eq_right (by decide)).trans ((ite_eq_right u).trans ?_)
          rw [q]; cases sum <;> rfl
end Zstd.Upstream

namespace Zstd.Upstream
open Zstd.Bits Zstd.Written Zstd.Seq Zstd.Dec

/-! ### Dictionaries -/
theorem Strict.dictionary {id : Nat} {bytes : List Nat} {a : At} (S : Strict id bytes a) : Written.Dictionary id bytes a := by
  obtain ⟨ws, huff, L, table, log, c, i0, i1, H, C, W, t, T, r, e⟩ := S
  refine ⟨ws, huff, L, table, log, c, i0, i1, ?_, W, t, fun p => ⟨(T p).1, (T p).2.1, (T p).2.2.2⟩, r, e⟩
  cases huff with
  | nil => cases H
  | cons h tl => exact ⟨h, tl ++ _, tl.length, rfl, C, H.weights _, List.drop_left.symm⟩

/-- What a dictionary of upstream's is for our decoder. -/
structure Begins (a : At) (d : Dictionary.Dictionary) : Prop where
  tree : Held a.keeps.tree d.huffmanTable
  tables : Has a.keeps.tables d.seqTables
  reps : d.reps = reps a.prev
  hist : a.hist = nums d.content
  good : a.keeps.Good

theorem fse_ok {p : Part} {L : Nat} {cs : List Int} {bytes t : List Nat} {c : Cursor} (hL : L ≤ (if p = .off then 8 else 9)) (hl : cs.length ≤ codes p) (two : 2 ≤ (cs.filter (· ≠ 0)).length)
    (P : Input.Probabilities bytes L cs bytes.length) (h : left c = bytes ++ t) : ∃ c', Dictionary.readFse c (symbolType p) = .ok (table L cs, c') ∧ left c' = t := by
  have P : Input.Probabilities (nums c.rest) L cs bytes.length := by rw [rest_eq, h]; exact P.more
  obtain ⟨r, r1, r2, r3⟩ := describe (k := .dictionary) (top := (symbolType p).maxAccuracyLog) (m := (symbolType p).maxSymbol) P (by revert hL; cases p <;> simp [symbolType] <;> exact id) (Nat.le_trans hl (codes_le p)) two
  obtain ⟨s1, s2⟩ := skip_ok (c := c) (n := bytes.length) (by rw [h, List.length_append]; omega)
  refine ⟨_, ?_, by rw [s2, h, List.drop_left]⟩
  unfold Dictionary.readFse
  refine (then_ok r1).trans ?_
  simp only [r2]; refine (then_ok s1).trans ?_; rfl

theorem table_well {p : Part} {L : Nat} {c : List Int} (v : Fse.Valid L c) (hl : c.length ≤ codes p) : (symbolType p).isWellFormedTable (table L c) = true := by
  have cn : codes p ≤ (symbolType p).numCodes := by cases p <;> decide
  have l9 := v.log.2
  rw [Sequences.SymbolType.isWellFormedTable_iff]
  refine ⟨⟨by unfold Fse.maxAccuracyLog; omega, by simp, fun i hi => ?_⟩, fun i hi => ?_⟩
  all_goals
    simp only [List.size_toArray, List.length_map, List.length_range] at hi
    obtain ⟨g1, g2, g3⟩ := cell_ok v hi
    have b := Input.bits_le L c i
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, List.size_toArray, List.length_map, List.length_range]
  · have := Nat.two_pow_pos (Fse.cell L c i).bits
    exact ⟨b, by omega⟩
  · omega
theorem tree_well {T : Huffman.Table} {lens : List Nat} {L : Nat} (K : Like T lens L) : T.isWellFormed = true := by
  rw [Huffman.Table.isWellFormed_iff]
  refine ⟨by have := K.log; unfold Huffman.dictionaryMaxCodeBits; omega, by rw [K.size, K.log.1], fun i hi => ?_⟩
  obtain ⟨e, h1, h2, h3, -⟩ := K.good i (by rw [← K.size]; exact hi)
  rw [Array.getElem?_eq_getElem hi] at h1; injection h1 with h1
  rw [h1]; exact ⟨by omega, by unfold maxSymbolValue; omega⟩

/-- **Upstream loads a dictionary as ours.** -/
theorem parse_ok {id : Nat} {b : ByteArray} {a : At} (S : Strict id (nums b) a) : ∃ d, Dictionary.parseDictionary strictestConfig b = .ok d ∧ d.id = id ∧ Begins a d := by
  have good := S.dictionary.good
  obtain ⟨ws, huff, L, tb, log, cs, i0, i1, H, C, W, t, T, r, e⟩ := S
  simp only [List.append_assoc] at e
  have n256 : ws.length ≤ 256 := by
    have : ws.dropLast.length ≤ 255 := by cases H <;> omega
    rw [List.length_dropLast] at this; omega
  have big : ¬ b.size < 8 := by
    have := congrArg List.length e; simp only [nums_length, List.length_append, le_length] at this; omega
  obtain ⟨R, R1, R2⟩ := huffman W C n256
  obtain ⟨m1, m2⟩ := readLE_ok (c := ⟨b, 0⟩) e (by decide)
  obtain ⟨k1, k2⟩ := readLE_ok m2 (by omega)
  obtain ⟨c1, a1, a2, -⟩ := header_ok H k2 R1
  obtain ⟨c2, b1, b2⟩ := fse_ok (p := .off) (T .off).1 (T .off).2.1 (T .off).2.2.1 (T .off).2.2.2.1 a2
  obtain ⟨c3, d1, d2⟩ := fse_ok (p := .ml) (T .ml).1 (T .ml).2.1 (T .ml).2.2.1 (T .ml).2.2.2.1 b2
  obtain ⟨c4, e1, e2⟩ := fse_ok (p := .ll) (T .ll).1 (T .ll).2.1 (T .ll).2.2.1 (T .ll).2.2.2.1 d2
  have q1 := r a.prev.r1 (by simp); have q2 := r a.prev.r2 (by simp); have q3 := r a.prev.r3 (by simp)
  obtain ⟨f1, f2⟩ := readLE_ok e2 (by omega)
  obtain ⟨g1, g2⟩ := readLE_ok f2 (by omega)
  obtain ⟨h1, h2⟩ := readLE_ok g2 (by omega)
  have rest := rest_eq { c4 with pos := c4.pos + 4 + 4 + 4 }
  rw [h2] at rest
  have rs : (Cursor.rest { c4 with pos := c4.pos + 4 + 4 + 4 }).size = a.hist.length := by rw [← nums_length, rest]
  have v : ∀ p, Fse.Valid (log p) (cs p) := fun p => good.tables p _ _ (T p).2.2.2.2
  suffices g : ∃ d, Dictionary.checked id (Cursor.rest { c4 with pos := c4.pos + 4 + 4 + 4 }) (some R) (some ⟨table (log .ll) (cs .ll), table (log .off) (cs .off), table (log .ml) (cs .ml)⟩) ⟨a.prev.r1, a.prev.r2, a.prev.r3⟩ true = .ok d ∧ d.id = id ∧ Begins a d by
    obtain ⟨d, d1', d2'⟩ := g
    refine ⟨d, ?_, d2'⟩
    unfold Dictionary.parseDictionary
    simp only
    rw [ite_eq_right big]
    refine (then_ok m1).trans ?_
    simp only
    rw [ite_eq_right (by decide)]
    refine (then_ok k1).trans ((then_ok a1).trans ((then_ok b1).trans ((then_ok d1).trans ((then_ok e1).trans ((then_ok f1).trans ((then_ok g1).trans ((then_ok h1).trans ?_)))))))
    refine (ite_eq_right ?_).trans d1'
    simp only [List.any_cons, List.any_nil, rs]; simp; omega
  unfold Dictionary.checked
  split
  · refine ⟨_, rfl, rfl, fun lens M h => ?_, fun p K h => ?_, rfl, rest.symm, good⟩
    · rw [t] at h; cases h; exact ⟨R, rfl, R2⟩
    · rw [(T p).2.2.2.2] at h; cases h; exact ⟨_, rfl, by cases p <;> rfl⟩
  · next n =>
    refine absurd ?_ n
    show (R.isWellFormed && Sequences.Tables.isWellFormed _) = true
    rw [tree_well R2]
    show ((symbolType .ll).isWellFormedTable _ && (symbolType .off).isWellFormedTable _ && (symbolType .ml).isWellFormedTable _) = true
    rw [table_well (v .ll) (T .ll).2.1, table_well (v .off) (T .off).2.1, table_well (v .ml) (T .ml).2.1]; rfl

/-! ### Frames -/
theorem le_mod : ∀ (k v : Nat), le k (v % 256 ^ k) = le k v
  | 0, _ => rfl
  | k + 1, v => by
    have h : v % 256 ^ (k + 1) = v % 256 + 256 * (v / 256 % 256 ^ k) := by rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    rw [le, le, h, show (v % 256 + 256 * (v / 256 % 256 ^ k)) % 256 = v % 256 by omega, show (v % 256 + 256 * (v / 256 % 256 ^ k)) / 256 = v / 256 % 256 ^ k by omega, le_mod k]

/-- **Upstream decodes a frame as ours.** -/
theorem frame_ok {sum : List Nat → Nat} {h : Head} {a : At} {out t : List Nat} {org file : ByteArray} {d : Dictionary.Dictionary} {c : Cursor} (F : Written.Frame sum h a (le 4 0xFD2FB528 ++ out) (nums org)) (A : Asks sum h org file) (B : Begins a d)
    (hi : h.id = 0 ∨ d.id = h.id) (e : left c = out ++ t) (hw : h.window < 2 ^ 32 ∨ (left c).getD 0 0 / 32 % 2 = 1) : ∃ c', Zstd.Frame.decodeFrameAfterMagic strictestConfig d c = .ok (org.data, c') ∧ left c' = t := by
  obtain ⟨head, blocks, b, H, hs, S, hb, ho⟩ := F
  obtain ⟨head', rfl⟩ : ∃ h', head = le 4 0xFD2FB528 ++ h' := by
    obtain ⟨_, _, _, _, _, _, _, _, _, e⟩ := H; exact ⟨_, by rw [e]; simp only [List.append_assoc]; rfl⟩
  simp only [List.append_assoc] at ho
  have ho := List.append_cancel_left ho
  subst ho
  simp only [List.append_assoc] at e
  obtain ⟨log, c1, p1, p2, -⟩ := head_ok H e hw fun n hn => by rw [hs n hn, nums_length]; exact A.size
  have dl : a.hist.length = d.content.size := by rw [B.hist, nums_length]
  rw [dl] at S
  have hl : ∀ v ∈ b.hist, v < 256 := by
    rw [hb, B.hist]; intro v hv
    rcases List.mem_append.1 hv with hv | hv <;> exact nums_lt _ v hv
  obtain ⟨made, c2, ctx, q1, q2, q3, -⟩ := blocks_ok (ctx := Zstd.Block.initialCtx strictestConfig h.window d) S ⟨rfl, rfl, B.tree, B.tables, B.reps, by rw [B.hist]; simp [nums], B.good⟩ p2 hl
  have mo : made = org.data := by
    rw [hb, B.hist] at q2
    exact congrArg ByteArray.data (nums_inj (List.append_cancel_left q2)).symm
  subst mo
  have fin : ∃ c', (if h.sum = true then (do
      let x ← c2.readUIntLE 4
      if (x.1 != bitField (Xxhash64.xxh64 ⟨org.data⟩ 0).toNat 0 32) = true then do
        throw DecodeError.checksumMismatch
        pure (org.data, x.2)
      else pure (org.data, x.2)) else pure (org.data, c2)) = (Except.ok (org.data, c') : DecodeResult (Array UInt8 × Cursor)) ∧ left c' = t := by
    by_cases hc : h.sum = true
    · rw [ite_eq_left hc] at q3 ⊢
      rw [← le_mod 4] at q3
      obtain ⟨r1, r2⟩ := readLE_ok q3 (Nat.mod_lt _ (by decide))
      refine ⟨_, (then_ok r1).trans ?_, r2⟩
      refine (ite_eq_right ?_).trans rfl
      have := A.sum hc
      rw [field_eq]; simp only [bne_iff_ne, ne_eq, Decidable.not_not, Nat.pow_zero, Nat.div_one]; exact this
    · rw [ite_eq_right hc] at q3 ⊢; exact ⟨c2, rfl, q3⟩
  obtain ⟨c', w1, w2⟩ := fin
  refine ⟨c', ?_, w2⟩
  unfold Zstd.Frame.decodeFrameAfterMagic
  refine (then_ok p1).trans ?_
  refine (ite_eq_right (by simp; omega)).trans ?_
  refine (then_ok q1).trans ?_
  cases hz : h.size with
  | none => exact w1
  | some n =>
    have : n = org.data.size := by rw [hs n hz, nums_length]; rfl
    refine (ite_eq_right (by simp [this])).trans ?_
    exact w1

/-- **What `EncodeAll` writes is what upstream reads.** -/
theorem decoded : Decoded := by
  intro sum bare h g a d org file F st sm A
  obtain ⟨frame, skip, e, sk, F⟩ := F
  have F := F a st
  obtain ⟨out, rfl⟩ : ∃ o, frame = le 4 0xFD2FB528 ++ o := by
    obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, _, e⟩, _, _, _, ho⟩ := F; exact ⟨_, by rw [ho, e]; simp only [List.append_assoc]; rfl⟩
  obtain ⟨D, D1, D2, D3⟩ : ∃ D, d.resolve strictestConfig = .ok D ∧ (h.id = 0 ∨ D.id = h.id) ∧ Begins a D := by
    cases sm with
    | none z => exact ⟨_, rfl, .inl z, nofun, nofun, rfl, rfl, raw_good⟩
    | raw z => exact ⟨_, rfl, .inl z, nofun, nofun, rfl, rfl, raw_good⟩
    | tables z S => obtain ⟨D, h1, h2, h3⟩ := parse_ok S; exact ⟨D, h1, by omega, h3⟩
  rw [List.append_assoc] at e
  obtain ⟨m1, m2⟩ := readLE_ok (c := ⟨file, 0⟩) e (by decide)
  have w := A.window
  rw [show nums file = _ from e] at w
  obtain ⟨c1, f1, f2⟩ := frame_ok F A D3 D2 m2 (by rw [m2]; exact w)
  have one : decodeNextFrame strictestConfig d ⟨file, 0⟩ = .ok (org.data, c1) := by
    unfold decodeNextFrame
    refine (then_ok m1).trans ?_
    refine (ite_eq_right (by decide)).trans ((then_ok D1).trans ((ite_eq_right (by decide)).trans f1))
  have big : 4 ≤ file.size := by
    have := congrArg List.length e; simp only [nums_length, List.length_append, le_length] at this; omega
  have at0 : ∀ c : Cursor, left c = [] → c.atEnd = true := fun c h => by simp only [Cursor.atEnd, remaining_eq, h]; rfl
  have at1 : ∀ c : Cursor, 4 ≤ (left c).length → ¬ c.atEnd = true := fun c h => by simp only [Cursor.atEnd, remaining_eq, decide_eq_true_eq]; omega
  have go : ∀ (k i : Nat) (c : Cursor) (o : Array UInt8), left c = skip → 2 ≤ k → ∃ s, forIn (List.range' i k) ((none, o, c) : Option (Array UInt8) × Array UInt8 × Cursor) (fun _ s =>
      if s.2.2.atEnd = true then pure (ForInStep.done (some s.2.1, s.2.1, s.2.2)) else do
        let x ← decodeNextFrame strictestConfig d s.2.2
        pure (ForInStep.yield (none, s.2.1 ++ x.1, x.2))) = (Except.ok (some o, s) : DecodeResult _) := by
    intro k i c o hc hk
    obtain ⟨k, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    rw [List.range'_succ, List.forIn_cons]
    rcases sk with rfl | ⟨-, u, hu, rfl⟩
    · exact ⟨(o, c), (then_ok (a := ForInStep.done (some o, o, c)) (ite_eq_left (at0 c hc))).trans rfl⟩
    · simp only [List.append_assoc] at hc
      obtain ⟨a1, a2⟩ := readLE_ok hc (by decide)
      obtain ⟨b1, b2⟩ := readLE_ok a2 (by omega)
      obtain ⟨d1, d2⟩ := skip_ok (n := u.length) (by rw [b2]; exact Nat.le_refl _)
      rw [b2, List.drop_length] at d2
      have nx : decodeNextFrame strictestConfig d c = .ok (#[], { c with pos := c.pos + 4 + 4 + u.length }) := by
        unfold decodeNextFrame
        refine (then_ok a1).trans ((ite_eq_left (by decide)).trans ((then_ok b1).trans ((then_ok d1).trans rfl)))
      refine ⟨(o, { c with pos := c.pos + 4 + 4 + u.length }), (then_ok (a := ForInStep.yield (none, o ++ #[], { c with pos := c.pos + 4 + 4 + u.length })) ((ite_eq_right (at1 c (by rw [hc]; simp only [List.length_append, le_length]; omega))).trans ((then_ok nx).trans rfl))).trans ?_⟩
      simp only
      rw [List.range'_succ, List.forIn_cons]
      refine (then_ok (a := ForInStep.done (some (o ++ #[]), o ++ #[], { c with pos := c.pos + 4 + 4 + u.length })) (ite_eq_left (at0 _ d2))).trans ?_
      simp only [Array.append_empty]; rfl
  obtain ⟨s, hs⟩ := go file.size 1 c1 (#[] ++ org.data) f2 (by omega)
  unfold decodeStrict decode decodeFrames
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [ite_eq_right (by show ¬ (file.size == 0) = true; simp only [beq_iff_eq]; omega), show [:file.size + 1].size = file.size + 1 by simp [Std.Legacy.Range.size], List.range'_succ, List.forIn_cons]
  have first := (then_ok (f := fun x => (pure (ForInStep.yield (none, #[] ++ x.1, x.2)) : DecodeResult (ForInStep (Option (Array UInt8) × Array UInt8 × Cursor)))) one)
  refine (then_ok (a := (some (#[] ++ org.data), s)) ?_).trans (by simp only [Array.empty_append]; rfl)
  refine (then_ok (a := ForInStep.yield (none, #[] ++ org.data, c1)) ((ite_eq_right (at1 ⟨file, 0⟩ (by show 4 ≤ (nums file).length; rw [nums_length]; exact big))).trans first)).trans hs
end Zstd.Upstream
