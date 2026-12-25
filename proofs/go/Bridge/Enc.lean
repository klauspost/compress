import Bridge.Bytes
import Zstd.AMD64.Enc
import Zstd.ARM64.Enc
import Zstd.Enc.Test
import encgo.lemmas
/-! The contract that go2lean trusts for `encodeSeqsChunk` is what the functions `encodeSeqs_…` do, on both processors. Not proved: `At`, that `encodeSeqsChunk` sets the fields of
the context as it should, and that Go's objects are apart. -/
open Go2Lean Bridge Zstd Zstd.Asm Zstd.Enc
open VG (Mem Addr Region InRegions)
namespace encgo
/-- The slices that the loop only reads. -/
structure Given where
  seqs : Slice seq
  tt : Part → Slice symbolTransform
  tb : Part → Slice UInt16
/-- Where the assembly finds what Go gives it. -/
structure Where where
  (ctx out seqs : Addr)
  (tt tb : Part → Addr)
/-- The number and the code of a sequence's part. -/
def num (q : seq) : Part → BitVec 32 | .off => q.offset.toBitVec | .ml => q.matchLen.toBitVec | .ll => q.litLen.toBitVec
def code (q : seq) : Part → BitVec 8 | .off => q.ofCode.toBitVec | .ml => q.mlCode.toBitVec | .ll => q.llCode.toBitVec
/-- They are in memory, and so is the output. -/
structure Holds (w : Where) (m : Mem) (g : Given) (out : Slice UInt8) : Prop where
  seqs : ∀ i, i < g.seqs.data.size → ∀ p : Part, m.readW (w.seqs + BitVec.ofNat 64 (16 * i + (8 - 4 * p.n))) 32 = num g.seqs.data[i]! p ∧ m (w.seqs + BitVec.ofNat 64 (16 * i + (14 - p.n))) = code g.seqs.data[i]! p
  tt : ∀ p c, c < (g.tt p).data.size → m.readW (w.tt p + BitVec.ofNat 64 (c * 8)) 32 = ((g.tt p).data[c]!).deltaNbBits.toBitVec ∧
    m.readW (w.tt p + BitVec.ofNat 64 (c * 8 + 4)) 16 = ((g.tt p).data[c]!).deltaFindState.toBitVec ∧ m (w.tt p + BitVec.ofNat 64 (c * 8 + 6)) = ((g.tt p).data[c]!).outBits.toBitVec
  tb : ∀ p i, i < (g.tb p).data.size → m.readW (w.tb p + BitVec.ofNat 64 (i * 2)) 16 = ((g.tb p).data[i]!).toBitVec
  out : bn m w.out out.data.size = nb out
/-- What the assembly's contract calls these, for the sequences behind number `stop` up to number `last`. -/
def given (w : Where) (g : Given) (stop last : Int64) (cap : Nat) (b : bitState) : Enc.Given :=
  ⟨w.ctx, w.out, w.seqs + BitVec.ofNat 64 (16 * (stop.toInt + 1).toNat), w.tt, w.tb, (last.toInt - stop.toInt).toNat, b.pos.toInt.toNat, cap, b.nb.toNat, fun p => (g.tb p).data.size⟩
/-- What `encodeSeqsChunk` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. `places` has only the sequences to write, and `whole`
says it of all. -/
structure At (v : Huff.V) (P : Addr) (m : Mem) (w : Where) (g : Given) (stop last : Int64) (cap : Nat) (b : bitState) (s : Part → UInt16) : Prop where
  arg : m.readW P 64 = w.ctx
  seqs : m.readW w.ctx 64 = w.seqs + BitVec.ofNat 64 (16 * last.toInt.toNat)
  count : (m.readW (w.ctx + 8) 64).toNat = (last.toInt - stop.toInt).toNat
  out : m.readW (w.ctx + 16) 64 = w.out
  wait : (m.readW (w.ctx + 40) 64).toNat = b.pos.toInt.toNat ∧ (m.readW (w.ctx + 48) 64).toNat = b.c.toNat ∧ (m.readW (w.ctx + 56) 64).toNat = b.nb.toNat
  tt : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (64 + 8 * p.n)) 64 = w.tt p
  tb : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (88 + 8 * p.n)) 64 = w.tb p
  states : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16 = (s p).toBitVec
  places : Places ((given w g stop last cap b).rd P) ((given w g stop last cap b).wr v P)
  whole : w.seqs.toNat + 16 * g.seqs.data.size < 2 ^ 48 ∧ ∀ r ∈ (given w g stop last cap b).wr v P, r.Disjoint ⟨w.seqs, 16 * g.seqs.data.size⟩

/-- What the contracts call these. -/
abbrev inp (g : Given) : In := ⟨fun | .off => (g.tt .off).data.toList.map (·.deltaNbBits.toNat) | .ml => (g.tt .ml).data.toList.map (·.deltaNbBits.toNat) | .ll => (g.tt .ll).data.toList.map (·.deltaNbBits.toNat),
  fun | .off => (g.tt .off).data.toList.map (·.deltaFindState.toInt) | .ml => (g.tt .ml).data.toList.map (·.deltaFindState.toInt) | .ll => (g.tt .ll).data.toList.map (·.deltaFindState.toInt),
  fun | .off => (g.tt .off).data.toList.map (·.outBits.toNat) | .ml => (g.tt .ml).data.toList.map (·.outBits.toNat) | .ll => (g.tt .ll).data.toList.map (·.outBits.toNat),
  fun | .off => (g.tb .off).data.toList.map (·.toNat) | .ml => (g.tb .ml).data.toList.map (·.toNat) | .ll => (g.tb .ll).data.toList.map (·.toNat),
  fun | .off => g.seqs.data.toList.map (·.offset.toNat) | .ml => g.seqs.data.toList.map (·.matchLen.toNat) | .ll => g.seqs.data.toList.map (·.litLen.toNat),
  fun | .off => g.seqs.data.toList.map (·.ofCode.toNat) | .ml => g.seqs.data.toList.map (·.mlCode.toNat) | .ll => g.seqs.data.toList.map (·.llCode.toNat)⟩
abbrev st (s : Part → UInt16) : Part → Nat := fun | .off => (s .off).toNat | .ml => (s .ml).toNat | .ll => (s .ll).toNat
theorem st_eq (s : Part → UInt16) (p : Part) : st s p = (s p).toNat := by cases p <;> rfl
abbrev fitsP (g : Given) (stop last : Int64) (s : Part → UInt16) : Prop := fits g.seqs stop last (g.tt .off) (g.tt .ml) (g.tt .ll) (g.tb .off) (g.tb .ml) (g.tb .ll) (s .off) (s .ml) (s .ll)
abbrev wroteP (g : Given) (stop last : Int64) (s : Part → UInt16) (o : Slice UInt8) (b : bitState) (s' : Part → UInt16) (o' : Slice UInt8) (b' : bitState) : Prop :=
  wrote g.seqs stop last (g.tt .off) (g.tt .ml) (g.tt .ll) (g.tb .off) (g.tb .ml) (g.tb .ll) (s .off) (s .ml) (s .ll) o b (s' .off) (s' .ml) (s' .ll) o' b'

theorem getD_map {α} [Inhabited α] {β} (s : Slice α) (f : α → β) {i : Nat} (h : i < s.data.size) (d : β) : (s.data.toList.map f).getD i d = f s.data[i]! := by simp [List.getD_eq_getElem?_getD, h]
variable {v : Huff.V} {P : Addr} {m m' : Mem} {w : Where} {g : Given} {stop last : Int64} {out : Slice UInt8} {b : bitState} {s : Part → UInt16}
theorem seq_eq (h : Holds w m g out) {cap : Nat} {j : Nat} (hj : (stop.toInt + 1).toNat + j < g.seqs.data.size) :
    (given w g stop last cap b).seq m j = (inp g).seq (stop.toInt + 1).toNat j := by
  have a : ∀ d, w.seqs + BitVec.ofNat 64 (16 * (stop.toInt + 1).toNat) + BitVec.ofNat 64 (16 * j + d) = w.seqs + BitVec.ofNat 64 (16 * ((stop.toInt + 1).toNat + j) + d) := fun d => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have H := h.seqs _ hj
  simp only [Enc.Given.seq, given, In.seq, Enc.Seq.mk.injEq]
  refine ⟨funext fun p => ?_, funext fun p => ?_⟩
  · rw [a, (H p).1]
    cases p
    · exact (getD_map g.seqs (·.offset.toNat) hj 0).symm
    · exact (getD_map g.seqs (·.matchLen.toNat) hj 0).symm
    · exact (getD_map g.seqs (·.litLen.toNat) hj 0).symm
  · rw [a, (H p).2]
    cases p
    · exact (getD_map g.seqs (·.ofCode.toNat) hj 0).symm
    · exact (getD_map g.seqs (·.mlCode.toNat) hj 0).symm
    · exact (getD_map g.seqs (·.llCode.toNat) hj 0).symm
/-- The tables agree where the contract looks. -/
theorem table_eq (h : Holds w m g out) {cap : Nat} (p : Part) : (∀ c, c < (g.tt p).data.size → ((given w g stop last cap b).table m p).bits c = ((inp g).table p).bits c ∧
    ((given w g stop last cap b).table m p).find c = ((inp g).table p).find c ∧ ((given w g stop last cap b).table m p).extra c = ((inp g).table p).extra c) ∧
    ∀ i, i < (g.tb p).data.size → ((given w g stop last cap b).table m p).next i = ((inp g).table p).next i := by
  refine ⟨fun c hc => ?_, fun i hi => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h.tt p c hc
    simp only [Enc.Given.table, given, In.table]
    rw [a1, a2, a3]
    cases p <;> exact ⟨(getD_map _ (·.deltaNbBits.toNat) hc 0).symm, (getD_map _ (·.deltaFindState.toInt) hc 0).symm, (getD_map _ (·.outBits.toNat) hc 0).symm⟩
  · simp only [Enc.Given.table, given, In.table]
    rw [h.tb p i hi]
    cases p <;> exact (getD_map _ (·.toNat) hi 0).symm

/-- What `Fits` asks for, of the memory. -/
theorem good_of (h : Holds w m g out) {cap : Nat} (h1 : -1 ≤ stop.toInt) (h2 : last.toInt < g.seqs.data.size) (h256 : ∀ p, (g.tt p).data.size = 256) (f : fitsP g stop last s) :
    ∃ ok : Part → Nat → Prop, (∀ p, ok p (s p).toNat) ∧ ∀ p x j, ok p x → j < (last.toInt - stop.toInt).toNat → let T := (given w g stop last cap b).table m p; let c := ((given w g stop last cap b).seq m j).code p
      let T' := (inp g).table p; let c' := ((inp g).seq (stop.toInt + 1).toNat j).code p
      (T.out x c ≤ p.log ∧ 0 ≤ T.place x c ∧ (T.place x c).toNat < (g.tb p).data.size ∧ ok p (T.step x c) ∧ T.extra c ≤ p.max) ∧ T.out x c = T'.out x c' ∧ T.step x c = T'.step x c' ∧ T.extra c = T'.extra c' := by
  obtain ⟨ok, o1, o2⟩ := f
  refine ⟨ok, fun p => by have := o1 p; cases p <;> exact this, fun p x j hx hj => ?_⟩
  have hs := seq_eq (last := last) (b := b) h (cap := cap) (j := j) (stop := stop) (by omega)
  have O := o2 p x j hx hj
  have c256 : ((inp g).seq (stop.toInt + 1).toNat j).code p < (g.tt p).data.size := by
    rw [h256, ← hs]; exact ((m _).isLt : _ < 2 ^ 8)
  obtain ⟨t1, t2⟩ := table_eq (last := last) (b := b) h (cap := cap) (stop := stop) p
  obtain ⟨e1, e2, e3⟩ := t1 _ c256
  dsimp only at O ⊢
  rw [hs]
  generalize ((inp g).seq (stop.toInt + 1).toNat j).code p = c at *
  have eo : ((given w g stop last cap b).table m p).out x c = ((inp g).table p).out x c := by simp only [Table.out, e1]
  have ep : ((given w g stop last cap b).table m p).place x c = ((inp g).table p).place x c := by simp only [Table.place, eo, e2]
  have O : ((inp g).table p).out x c ≤ (most p).1 ∧ 0 ≤ ((inp g).table p).place x c ∧ (((inp g).table p).place x c).toNat < ((inp g).next p).length ∧ ok p (((inp g).table p).step x c) ∧ ((inp g).table p).extra c ≤ (most p).2 := O
  have ln : ((inp g).next p).length = (g.tb p).data.size := by cases p <;> simp
  rw [ln] at O
  have es : ((given w g stop last cap b).table m p).step x c = ((inp g).table p).step x c := by simp only [Table.step, ep]; exact t2 _ O.2.2.1
  refine ⟨⟨?_, by rw [ep]; exact O.2.1, by rw [ep]; exact O.2.2.1, by rw [es]; exact O.2.2.2.1, ?_⟩, eo, es, e3⟩
  · rw [eo]; have := O.1; cases p <;> exact this
  · rw [e3]; have := O.2.2.2.2; cases p <;> exact this
theorem seqs_congr {T T' : Part → Table} {q q' : Nat → Enc.Seq} {ok : Part → Nat → Prop} : ∀ n, (∀ j, j < n → (q j).val = (q' j).val) →
    (∀ p x j, ok p x → j < n → ok p ((T p).step x ((q j).code p)) ∧ (T p).out x ((q j).code p) = (T' p).out x ((q' j).code p) ∧ (T p).step x ((q j).code p) = (T' p).step x ((q' j).code p) ∧
      (T p).extra ((q j).code p) = (T' p).extra ((q' j).code p)) → ∀ (b : Bits) (x : Part → Nat), (∀ p, ok p (x p)) → Enc.seqs T q n (b, x) = Enc.seqs T' q' n (b, x)
  | 0, _, _, _, _, _ => rfl
  | n + 1, hq, h, b, x, hx => by
    have E : seqStep T (b, x) (q n) = seqStep T' (b, x) (q' n) := by
      simp only [seqStep, List.foldl, hq n (Nat.lt_succ_self n), (h _ _ n (hx _) (Nat.lt_succ_self n)).2.1, (h _ _ n (hx _) (Nat.lt_succ_self n)).2.2.1, (h _ _ n (hx _) (Nat.lt_succ_self n)).2.2.2]
    rw [Enc.seqs, Enc.seqs, ← E]
    exact seqs_congr n (fun j hj => hq j (by omega)) (fun p x j a hj => h p x j a (by omega)) _ _ fun p => (h p _ n (hx p) (Nat.lt_succ_self n)).1

theorem start_eq {cap : Nat} (e : At v P m w g stop last cap b s) : (given w g stop last cap b).start m = (⟨b.c.toNat, b.nb.toNat⟩, st s) := by
  have : (fun p : Part => (m.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16).toNat) = st s := funext fun p => by rw [e.states p, st_eq]; rfl
  simp only [Enc.Given.start, given, e.wait.2.1, this]
/-- What `encodeSeqsChunk` asks for is what the assembly does. -/
theorem pre_of {cap : Nat} (e : At v P m w g stop last cap b s) (h : Holds w m g out) (h1 : -1 ≤ stop.toInt) (h12 : stop.toInt < last.toInt) (h2 : last.toInt < g.seqs.data.size)
    (h0 : 0 ≤ b.pos.toInt) (room : b.pos.toInt + 12 * (last.toInt - stop.toInt) + 16 ≤ cap) (hb : b.nb.toNat ≤ 37) (hf : few b) (h256 : ∀ p, (g.tt p).data.size = 256)
    (f : fitsP g stop last s) : Enc.Pre (given w g stop last cap b) v P m := by
  refine ⟨e.arg, fun _ => ?_, e.count, e.out, e.wait.1, e.tt, e.tb, ⟨e.wait.2.2, hb, ?_⟩, ?_, ?_, e.places⟩
  · refine e.seqs.trans ?_
    simp only [given]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  · show (m.readW (w.ctx + 48) 64).toNat < _
    rw [e.wait.2.1]; exact hf
  · show b.pos.toInt.toNat + (b.nb.toNat + 89 * (last.toInt - stop.toInt).toNat) / 8 + 8 ≤ cap
    omega
  · obtain ⟨ok, o1, o2⟩ := good_of (b := b) h (cap := cap) h1 h2 h256 f
    refine ⟨ok, fun p => ?_, fun p x j a c => (o2 p x j a c).1⟩
    rw [start_eq e]; show ok p (st s p); rw [st_eq]; exact o1 p
theorem seqs_eq {cap : Nat} (e : At v P m w g stop last cap b s) (h : Holds w m g out) (h1 : -1 ≤ stop.toInt) (h2 : last.toInt < g.seqs.data.size) (h256 : ∀ p, (g.tt p).data.size = 256)
    (f : fitsP g stop last s) : Enc.seqs ((given w g stop last cap b).table m) ((given w g stop last cap b).seq m) (last.toInt - stop.toInt).toNat ((given w g stop last cap b).start m) =
      Enc.seqs (inp g).table ((inp g).seq (stop.toInt + 1).toNat) (last.toInt - stop.toInt).toNat (⟨b.c.toNat, b.nb.toNat⟩, st s) := by
  obtain ⟨ok, o1, o2⟩ := good_of (b := b) h (cap := cap) h1 h2 h256 f
  rw [start_eq e]
  refine seqs_congr (ok := ok) _ (fun j hj => ?_) (fun p x j a c => ?_) _ _ fun p => by rw [st_eq]; exact o1 p
  · rw [seq_eq (last := last) (b := b) h (cap := cap) (by omega)]
  · obtain ⟨⟨-, -, -, k, -⟩, a1, a2, a3⟩ := o2 p x j a c
    exact ⟨k, a1, a2, a3⟩

/-- What a function leaves in memory are values of the model, and they are what the contract says. -/
theorem wrote_of (e : At v P m w g stop last out.data.size b s) (h : Holds w m g out) (h1 : -1 ≤ stop.toInt) (h2 : last.toInt < g.seqs.data.size)
    (h256 : ∀ p, (g.tt p).data.size = 256) (f : fitsP g stop last s) (r : Enc.Post (given w g stop last out.data.size b) v P m m') :
    ∃ (b' : bitState) (s' : Part → UInt16) (out' : Slice UInt8), Holds w m' g out' ∧ out'.data.size = out.data.size ∧
      m'.readW (w.ctx + 40) 64 = b'.pos.toBitVec ∧ m'.readW (w.ctx + 48) 64 = b'.c.toBitVec ∧ m'.readW (w.ctx + 56) 64 = b'.nb.toBitVec ∧
      (∀ p : Part, m'.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16 = (s' p).toBitVec) ∧ 0 ≤ b'.pos.toInt ∧ wroteP g stop last s out b s' out' b' := by
  obtain ⟨k, n, r⟩ := r
  have E := seqs_eq e h h1 h2 h256 f
  have fit : b.pos.toInt.toNat + k + 8 ≤ out.data.size := r.fits
  have low := e.places.low; have ap := e.places.apart
  simp only [Enc.Given.wr, given, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append, List.pairwise_cons] at low ap
  obtain ⟨⟨⟨apo, -⟩, aps, -⟩, -⟩ := ap
  obtain ⟨-, l1, l2, -⟩ := low
  -- What is apart from all that a function may write is as it was.
  have keep : ∀ q : Region, (∀ r ∈ (given w g stop last out.data.size b).wr v P, r.Disjoint q) → ∀ a, q.Contains a 1 → m' a = m a := by
    intro q hq a ha
    simp only [Enc.Given.wr, given, List.cons_append, List.nil_append, List.forall_mem_cons] at hq
    obtain ⟨b1, b2, b3⟩ := hq
    refine r.same a ?_
    have b1 := b1 a; have b2 := b2 a
    simp only [Region.Contains] at b1 b2 ha
    rintro ⟨r', hr', c⟩
    simp only [given, List.mem_cons] at hr'
    rcases hr' with rfl | rfl | rfl | hr'
    · simp only [Region.Contains] at c; exact b1 (by bv_omega) ha
    · simp only [Region.Contains] at c; exact b1 (by bv_omega) ha
    · simp only [Region.Contains] at c; exact b2 (by bv_omega) ha
    · exact b3 r' hr' a c ha
  have kr : ∀ q : Region, (∀ r ∈ (given w g stop last out.data.size b).wr v P, r.Disjoint q) → q.base.toNat + q.len < 2 ^ 48 → ∀ d l, d + l ≤ q.len →
      (m'.read (q.base + BitVec.ofNat 64 d) l).toNat = (m.read (q.base + BitVec.ofNat 64 d) l).toNat := fun q hq lo d l hd =>
    read_same fun i hi => keep q hq _ (by simp only [Region.Contains]; bv_omega)
  have kd : ∀ q ∈ (given w g stop last out.data.size b).rd P, (∀ r ∈ (given w g stop last out.data.size b).wr v P, r.Disjoint q) ∧ q.base.toNat + q.len < 2 ^ 48 := fun q hq =>
    ⟨fun r hr => e.places.apart.2 r hr q hq, e.places.low q (List.mem_append_left _ hq)⟩
  have k32 : ∀ q : Region, (∀ r ∈ (given w g stop last out.data.size b).wr v P, r.Disjoint q) ∧ q.base.toNat + q.len < 2 ^ 48 → ∀ d, d + 4 ≤ q.len →
      m'.readW (q.base + BitVec.ofNat 64 d) 32 = m.readW (q.base + BitVec.ofNat 64 d) 32 := fun q hq d hd =>
    BitVec.eq_of_toNat_eq (by simpa only [Mem.readW, BitVec.setWidth_eq] using kr q hq.1 hq.2 d 4 hd)
  have k16 : ∀ q : Region, (∀ r ∈ (given w g stop last out.data.size b).wr v P, r.Disjoint q) ∧ q.base.toNat + q.len < 2 ^ 48 → ∀ d, d + 2 ≤ q.len →
      m'.readW (q.base + BitVec.ofNat 64 d) 16 = m.readW (q.base + BitVec.ofNat 64 d) 16 := fun q hq d hd =>
    BitVec.eq_of_toNat_eq (by simpa only [Mem.readW, BitVec.setWidth_eq] using kr q hq.1 hq.2 d 2 hd)
  have k8 : ∀ q : Region, (∀ r ∈ (given w g stop last out.data.size b).wr v P, r.Disjoint q) ∧ q.base.toNat + q.len < 2 ^ 48 → ∀ d, d + 1 ≤ q.len →
      m' (q.base + BitVec.ofNat 64 d) = m (q.base + BitVec.ofNat 64 d) := fun q hq d hd => by
    have := hq.2; exact keep q hq.1 _ (by simp only [Region.Contains]; bv_omega)
  let out' : Slice UInt8 := slice m' w.out out.data.size out.size_lt
  have os : out'.data.size = out.data.size := slice_size
  have ob : bn m' w.out out.data.size = nb out' := slice_bn.symm
  let b' : bitState := { c := ⟨m'.readW (w.ctx + 48) 64⟩, nb := ⟨m'.readW (w.ctx + 56) 64⟩, pos := int m' (w.ctx + 40) }
  let s' : Part → UInt16 := fun p => ⟨m'.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16⟩
  have us := out.size_lt
  have pp : (m'.readW (w.ctx + 40) 64).toNat = b.pos.toInt.toNat + k := r.outPos
  have pi : b'.pos.toInt = b.pos.toInt.toNat + k := int_num pp (by omega)
  have pd : b'.pos.toInt.toNat - b.pos.toInt.toNat = k := by omega
  have bg : ∀ i, i < out.data.size → (nb out').getD i 0 = (m' (w.out + BitVec.ofNat 64 i)).toNat := fun i hi => by rw [← ob, bn_get hi]
  refine ⟨b', s', out', ⟨fun i hi p => ?_, fun p c hc => ?_, fun p i hi => ?_, by rw [os]; exact ob⟩, os, rfl, rfl, rfl, fun _ => rfl, by omega, ?_⟩
  · have q : (∀ r ∈ (given w g stop last out.data.size b).wr v P, r.Disjoint ⟨w.seqs, 16 * g.seqs.data.size⟩) ∧ (⟨w.seqs, 16 * g.seqs.data.size⟩ : Region).base.toNat + (⟨w.seqs, 16 * g.seqs.data.size⟩ : Region).len < 2 ^ 48 :=
      ⟨e.whole.2, e.whole.1⟩
    have pn : p.n ≤ 2 := by cases p <;> decide
    have := h.seqs i hi p
    exact ⟨(k32 _ q (16 * i + (8 - 4 * p.n)) (by dsimp only; omega)).trans this.1, (k8 _ q (16 * i + (14 - p.n)) (by dsimp only; omega)).trans this.2⟩
  · have q := kd ⟨w.tt p, 2048⟩ (by cases p <;> simp [Enc.Given.rd, given])
    have := h.tt p c hc; have := h256 p
    exact ⟨(k32 _ q (c * 8) (by dsimp only; omega)).trans (h.tt p c hc).1, (k16 _ q (c * 8 + 4) (by dsimp only; omega)).trans (h.tt p c hc).2.1, (k8 _ q (c * 8 + 6) (by dsimp only; omega)).trans (h.tt p c hc).2.2⟩
  · have q := kd ⟨w.tb p, 2 * (g.tb p).data.size⟩ (by cases p <;> simp [Enc.Given.rd, given])
    exact (k16 _ q (i * 2) (by dsimp only; omega)).trans (h.tb p i hi)
  · have R : Enc.seqs ((given w g stop last out.data.size b).table m) ((given w g stop last out.data.size b).seq m) (given w g stop last out.data.size b).cnt ((given w g stop last out.data.size b).start m) = _ := E
    have r1 := r.len; have r2 := r.out; have r3 := r.bitCont; have r4 := r.states; have r5 : b'.nb.toNat = n := r.nBits
    rw [R] at r1 r2 r3 r4
    have nl : (nb out').length = out.data.size := by rw [nb_len, os]
    show In.Wrote (inp g) (stop.toInt + 1).toNat (last.toInt - stop.toInt).toNat (st s) (nb out) ⟨b.c.toNat, b.nb.toNat, b.pos.toInt.toNat⟩ (st s') (nb out') ⟨b'.c.toNat, b'.nb.toNat, b'.pos.toInt.toNat⟩
    refine ⟨funext fun p => ?_, ⟨by dsimp only; omega, by dsimp only; rw [nl]; omega⟩, ?_, ⟨?_, ?_⟩, fun i hi => ?_, ?_⟩
    · rw [st_eq]; exact r4 p
    · dsimp only
      rw [← ob, ← h.out]
      simp only [bn, ← List.map_take, List.take_range]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      rw [r.same]
      rintro ⟨r', hr', c⟩
      simp only [given, List.mem_cons] at hr'
      have B := l2
      have z1 := apo (w.out + BitVec.ofNat 64 i)
      simp only [Region.Contains] at z1
      rcases hr' with rfl | rfl | rfl | hr'
      · simp only [Region.Contains] at c; exact z1 (by bv_omega) (by bv_omega)
      · simp only [Region.Contains] at c; exact z1 (by bv_omega) (by bv_omega)
      · simp only [Region.Contains] at c; bv_omega
      · exact aps r' hr' _ (by simp only [Region.Contains]; bv_omega) c
    · dsimp only; rw [pd, r5]; exact r1.1
    · dsimp only; rw [r5]; refine r1.2.imp id fun x => ?_
      exact x
    · dsimp only at hi ⊢
      rw [bg _ (by omega)]
      refine (congrArg BitVec.toNat (r2 i (by omega))).trans ?_
      rw [BitVec.toNat_ofNat]
    · dsimp only; rw [pd]; exact r3
/-- amd64, with BMI2 and without. -/
theorem encode_amd64 (bmi2 : Bool) {v : VG.X86_64.State} (e : At (AMD64.kind bmi2) P v.mem w g stop last out.data.size b s) (h : Holds w v.mem g out) (h1 : -1 ≤ stop.toInt) (h12 : stop.toInt < last.toInt)
    (h2 : last.toInt < g.seqs.data.size) (h0 : 0 ≤ b.pos.toInt) (room : b.pos.toInt + 12 * (last.toInt - stop.toInt) + 16 ≤ out.data.size) (hb : b.nb.toNat ≤ 37) (hf : few b)
    (h256 : ∀ p, (g.tt p).data.size = 256) (f : fitsP g stop last s)
    (rd : v.rd = (given w g stop last out.data.size b).rd P) (wr : v.wr = (given w g stop last out.data.size b).wr (AMD64.kind bmi2) P) (sp : (v.gpr .rsp).toNat + 64 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval (AMD64.enc bmi2) (fun u => (∃ (b' : bitState) (s' : Part → UInt16) (out' : Slice UInt8), Holds w u.mem g out' ∧ out'.data.size = out.data.size ∧
      u.mem.readW (w.ctx + 40) 64 = b'.pos.toBitVec ∧ u.mem.readW (w.ctx + 48) 64 = b'.c.toBitVec ∧ u.mem.readW (w.ctx + 56) 64 = b'.nb.toBitVec ∧
      (∀ p : Part, u.mem.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16 = (s' p).toBitVec) ∧ 0 ≤ b'.pos.toInt ∧ wroteP g stop last s out b s' out' b') ∧ u.gpr .rsp = v.gpr .rsp) (AMD64.enc bmi2 .entry) v :=
  (AMD64.encodeSeqs_vg bmi2 (pre_of e h h1 h12 h2 h0 room hb hf h256 f) rd wr sp).mono fun _ r => ⟨wrote_of e h h1 h2 h256 f r.1, r.2⟩
/-- arm64 -/
theorem encode_arm64 {v : VG.AArch64.State} (e : At .arm64 P v.mem w g stop last out.data.size b s) (h : Holds w v.mem g out) (h1 : -1 ≤ stop.toInt) (h12 : stop.toInt < last.toInt)
    (h2 : last.toInt < g.seqs.data.size) (h0 : 0 ≤ b.pos.toInt) (room : b.pos.toInt + 12 * (last.toInt - stop.toInt) + 16 ≤ out.data.size) (hb : b.nb.toNat ≤ 37) (hf : few b)
    (h256 : ∀ p, (g.tt p).data.size = 256) (f : fitsP g stop last s)
    (rd : v.rd = (given w g stop last out.data.size b).rd P) (wr : v.wr = (given w g stop last out.data.size b).wr .arm64 P) (sp : v.sp.toNat + 72 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval ARM64.enc (fun u => (∃ (b' : bitState) (s' : Part → UInt16) (out' : Slice UInt8), Holds w u.mem g out' ∧ out'.data.size = out.data.size ∧
      u.mem.readW (w.ctx + 40) 64 = b'.pos.toBitVec ∧ u.mem.readW (w.ctx + 48) 64 = b'.c.toBitVec ∧ u.mem.readW (w.ctx + 56) 64 = b'.nb.toBitVec ∧
      (∀ p : Part, u.mem.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16 = (s' p).toBitVec) ∧ 0 ≤ b'.pos.toInt ∧ wroteP g stop last s out b s' out' b') ∧ ARM64.Kept v u) (ARM64.enc .entry) v :=
  (ARM64.encodeSeqs_vg (pre_of e h h1 h12 h2 h0 room hb hf h256 f) rd wr sp).mono fun _ r => ⟨wrote_of e h h1 h2 h256 f r.1, r.2⟩
end encgo

/-! `At`, `Holds`, `few` and `fits` can all be true, with the memory of `proofs/Zstd/Enc/Test.lean`: one sequence, and tables of two states. -/
namespace encgo
def exWhere : Where := ⟨0x2000, 0x3000, 0x4000, fun _ => 0x5000, fun _ => 0x6000⟩
def exTT : Slice symbolTransform := ⟨#[{ deltaNbBits := 0xFFFE, deltaFindState := -1, outBits := 3 }] ++ Array.replicate 255 default, by simp⟩
theorem ex_size : exTT.data.size = 256 := by decide +kernel
attribute [local irreducible] exTT
def exGiven : encgo.Given := ⟨⟨#[{ (default : seq) with litLen := 5, matchLen := 6, offset := 7 }], by simp⟩, fun _ => exTT, fun _ => ⟨#[2, 3], by simp⟩⟩
def exState : Part → UInt16 | .ml => 3 | _ => 2
def exWait : bitState := { c := 5, nb := 3, pos := 2 }
example (v : Huff.V) : At v 0x1000 Enc.sampleMem exWhere exGiven (-1) 0 64 exWait exState where
  arg := by decide +kernel
  seqs := by decide +kernel
  count := by decide +kernel
  out := by decide +kernel
  wait := by decide +kernel
  tt p := by cases p <;> decide +kernel
  tb p := by cases p <;> decide +kernel
  states p := by cases p <;> decide +kernel
  places := by cases v <;> exact Fse.places_of (by decide +kernel)
  whole := by
    refine ⟨by decide +kernel, ?_⟩
    have := (Fse.places_of (rd := [⟨0x4000, 16⟩]) (wr := (given exWhere exGiven (-1) 0 64 exWait).wr v 0x1000) (by cases v <;> decide +kernel)).apart.2
    exact fun r hr => this r hr _ (List.mem_singleton.2 rfl)
example : Holds exWhere Enc.sampleMem exGiven ⟨Array.replicate 64 0, by simp⟩ where
  seqs i hi p := by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    cases p <;> decide +kernel
  tt p c hc := by
    have a : ∀ j, j < 8 → ∀ k, k < 32 → Enc.sampleMem.readW (0x5000 + BitVec.ofNat 64 ((32 * j + k) * 8)) 32 = (exTT.data[32 * j + k]!).deltaNbBits.toBitVec ∧
      Enc.sampleMem.readW (0x5000 + BitVec.ofNat 64 ((32 * j + k) * 8 + 4)) 16 = (exTT.data[32 * j + k]!).deltaFindState.toBitVec ∧ Enc.sampleMem (0x5000 + BitVec.ofNat 64 ((32 * j + k) * 8 + 6)) = (exTT.data[32 * j + k]!).outBits.toBitVec := by
      decide +kernel
    have hc : c < 256 := Nat.lt_of_lt_of_eq hc ex_size
    have := a (c / 32) (Nat.div_lt_of_lt_mul hc) (c % 32) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this; exact this
  tb p i hi := by
    have : ∀ i, i < 2 → Enc.sampleMem.readW (0x6000 + BitVec.ofNat 64 (i * 2)) 16 = ((#[2, 3] : Array UInt16)[i]!).toBitVec := by decide +kernel
    exact this i hi
  out := by decide +kernel
example : few exWait := by unfold few; decide
example : fitsP exGiven (-1) 0 exState := by
  refine ⟨fun _ s => s = 2 ∨ s = 3, fun p => by cases p <;> decide +kernel, fun p s j h hj => ?_⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  rcases h with rfl | rfl <;> cases p <;> decide +kernel
end encgo
