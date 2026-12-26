import Bridge.Huff1
import Zstd.AMD64.Huff4
import Zstd.ARM64.Huff4
import huffgo.lemmas4
/-! The same for the three `decompress4x_…main_loop_asm`: `looped4` holds for what a loop leaves in memory. Not proved: `At4`, that `Decompress4X` sets the fields of the
context as it should, and that Go's objects are apart. -/
open Go2Lean Bridge Zstd Zstd.Asm Zstd.Huff Zstd.Huff4
open VG (Mem Addr Region InRegions)
namespace huffgo

theorem S.lt (i : S) : i.n < 4 := by cases i <;> decide
theorem S.of {j : Nat} (h : j < 4) : ∃ i : S, i.n = j := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨.s0, rfl⟩
  · exact ⟨.s1, rfl⟩
  · exact ⟨.s2, rfl⟩
  · exact ⟨.s3, rfl⟩

/-- A place in the reader of stream `j`, in the array of four. -/
def rdAt (w : Where) (j d : Nat) : Addr := w.br + BitVec.ofNat 64 (48 * j + d)
/-- The decoder `d`, the readers `br`, the output `dst` and the input `src` are in memory. -/
structure Holds4 (w : Where) (m : Mem) (d : Decoder) (br : Slice bitReaderShifted) (dst src : Slice UInt8) : Prop where
  src : bn m w.src src.data.size = nb src
  off : ∀ j, j < 4 → (m.readW (rdAt w j 24) 64).toNat = (br.data[j]!).off.toNat
  value : ∀ j, j < 4 → (m.readW (rdAt w j 32) 64).toNat = (br.data[j]!).value.toNat
  bitsRead : ∀ j, j < 4 → (m (rdAt w j 40)).toNat = (br.data[j]!).bitsRead.toNat
  out : bn m w.out dst.data.size = nb dst
  tbl : ∀ x, x < d.dt.single.data.size → (m.readW (w.tbl + BitVec.ofNat 64 (2 * x)) 16).toNat = (d.dt.single.data[x]!).entry.toNat

/-- What the assembly's contract calls these. -/
def given4 (w : Where) (d : Decoder) (br : Slice bitReaderShifted) (dst src : Slice UInt8) (ev limit : Int64) : Huff4.Given :=
  ⟨w.ctx, w.br, w.tbl, w.out, w.src, src.data.size, dst.data.size, ev.toInt.toNat, limit.toInt.toNat, tb d, fun i => from4 (nb src) i.n,
    fun i => from4 (nb src) i.n + (br.data[i.n]!).off.toNat, fun i => (br.data[i.n]!).bitsRead.toNat⟩

/-- What `Decompress4X` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. `ip` and `inp` are its pointers into the input: to
the window of each reader, and to its stream. -/
structure At4 (v : V) (P : Addr) (m : Mem) (w : Where) (d : Decoder) (br : Slice bitReaderShifted) (dst src : Slice UInt8) (ev limit : Int64) : Prop where
  arg : m.readW P 64 = w.ctx
  ptrs : m.readW w.ctx 64 = w.br ∧ m.readW (w.ctx + 16) 64 = w.out ∧ m.readW (w.ctx + 32) 64 = w.tbl ∧
    m.readW (w.ctx + 48) 64 = w.out + BitVec.ofNat 64 limit.toInt.toNat ∧ m.readW (w.ctx + 56) 64 = w.src
  peekBits : (m (w.ctx + 8)).toNat = 64 - d.actualTableLog.toNat
  dstEvery : (m.readW (w.ctx + 24) 64).toNat = ev.toInt.toNat
  ip : ∀ j, j < 4 → m.readW (w.ctx + BitVec.ofNat 64 (64 + 8 * j)) 64 = w.src + BitVec.ofNat 64 (from4 (nb src) j + (br.data[j]!).off.toNat)
  inp : ∀ j, j < 4 → m.readW (rdAt w j 0) 64 = w.src + BitVec.ofNat 64 (from4 (nb src) j)
  places : Places ((given4 w d br dst src ev limit).rd P) ((given4 w d br dst src ev limit).wr v P)
  whole : 2 * d.dt.single.data.size + w.tbl.toNat < 2 ^ 48 ∧ ∀ r ∈ (given4 w d br dst src ev limit).wr v P, r.Disjoint ⟨w.tbl, 2 * d.dt.single.data.size⟩

variable {v : V} {P : Addr} {m m' : Mem} {w : Where} {d : Decoder} {br : Slice bitReaderShifted} {dst src : Slice UInt8} {ev limit : Int64} {z : Z}
theorem N_eq4 (h : Holds4 w m d br dst src) : (m.read w.src src.data.size).toNat = stream (nb src) := by rw [← h.src, stream_bn]
/-- The window of a reader is the same in its stream and in the input. -/
theorem cont_part {src inn : List Nat} {s o c : Nat} (h : Within src inn s) (hb : ∀ b ∈ src, b < 256) (ho : o + 8 ≤ inn.length) : cont (stream inn) o c = cont (stream src) (s + o) c := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [cont_bit, cont_bit]
  by_cases a : i < 64
  · rw [h.bit hb (by omega), show 8 * s + (8 * o + (i - c)) = 8 * (s + o) + (i - c) by omega]
  · simp [a]

theorem pre_of4 (e : At4 v P m w d br dst src ev limit) (h : Holds4 w m d br dst src) (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log) (ha : asked4 br dst ev limit src) :
    Huff4.Pre (given4 w d br dst src ev limit) z v P m := by
  obtain ⟨-, -, -, ha⟩ := ha
  have R : ∀ j, j < 4 → from4 (nb src) j + (br.data[j]!).off.toNat + 8 ≤ src.data.size ∧ (br.data[j]!).bitsRead.toNat ≤ 7 ∧
      (br.data[j]!).value.toNat = cont (stream (nb src)) (from4 (nb src) j + (br.data[j]!).off.toNat) (br.data[j]!).bitsRead.toNat := fun j hj => by
    obtain ⟨a, f⟩ := ha.streams j hj
    have l : from4 (nb src) j + (nb (br.data[j]!).«in»).length ≤ (nb src).length := a.1
    have fw : (br.data[j]!).off.toNat + 8 ≤ (nb (br.data[j]!).«in»).length := f.window
    exact ⟨by rw [nb_len] at l; rw [nb_len] at l fw; omega, f.few, f.toOk.cont.trans (cont_part a nb_lt fw)⟩
  refine ⟨hv.1, hz, e.arg, e.ptrs, e.peekBits, e.dstEvery, fun i => e.ip i.n (S.lt i), fun i => e.inp i.n (S.lt i), fun i => BitVec.eq_of_toNat_eq ?_, fun i => h.bitsRead i.n (S.lt i), fun i => ?_,
    ha.room, fun x hx => ?_, e.places⟩
  · obtain ⟨a, b, c⟩ := R i.n (S.lt i)
    refine (h.value i.n (S.lt i)).trans (c.trans (Eq.trans ?_ (cont_at (n := src.data.size) a).symm))
    rw [show (m.read (given4 w d br dst src ev limit).src src.data.size).toNat = stream (nb src) from N_eq4 h]; rfl
  · obtain ⟨a, b, -⟩ := R i.n (S.lt i)
    exact ⟨a, b, by show from4 (nb src) i.n ≤ src.data.size; omega⟩
  · have := tb_entry hv hx
    exact (h.tbl x this.1).trans this.2.symm

set_option maxHeartbeats 1000000 in
/-- The readers that are in memory, with the inputs of `br`. -/
def readers (w : Where) (m : Mem) (br : Slice bitReaderShifted) : Slice bitReaderShifted :=
  ⟨((List.range 4).map fun j => { «in» := (br.data[j]!).«in», off := ⟨m.readW (rdAt w j 24) 64⟩, value := ⟨m.readW (rdAt w j 32) 64⟩, bitsRead := ⟨m (rdAt w j 40)⟩ : bitReaderShifted }).toArray, by simp⟩
theorem readers_at {j : Nat} (hj : j < 4) : (readers w m br).data[j]! = { «in» := (br.data[j]!).«in», off := ⟨m.readW (rdAt w j 24) 64⟩, value := ⟨m.readW (rdAt w j 32) 64⟩, bitsRead := ⟨m (rdAt w j 40)⟩ } := by simp [readers, hj]
/-- What a loop does not give back is as it was, also the slices in the readers, which `readers` takes from before the call. -/
def Others4 (w : Where) (dst : Slice UInt8) (v : V) (P : Addr) (m m' : Mem) : Prop :=
  ∀ a, ¬ InRegions (⟨w.ctx + 40, 8⟩ :: ⟨w.out, dst.data.size⟩ :: (stack (frame v) P ++ (List.range 4).map fun j => ⟨rdAt w j 24, 16⟩)) a 1 → m' a = m a
/-- What a loop leaves in memory is what the contract says. -/
theorem looped_of4 (e : At4 v P m w d br dst src ev limit) (h : Holds4 w m d br dst src) (hv : valid d) (ha : asked4 br dst ev limit src) (p : Huff4.Post (given4 w d br dst src ev limit) z v P m m') :
    (Holds4 w m' d (readers w m' br) (slice m' w.out dst.data.size dst.size_lt) src ∧ Others4 w dst v P m m') ∧
      looped4 d br (readers w m' br) dst (slice m' w.out dst.data.size dst.size_lt) ev limit src (int m' (w.ctx + 40)) := by
  obtain ⟨k, o, c, l⟩ := p; obtain ⟨hs, hd⟩ := e.whole
  obtain ⟨b4, -, -, ask⟩ := ha
  obtain ⟨r1, r2⟩ := ask.room
  have hN : (given4 w d br dst src ev limit).N m = stream (nb src) := N_eq4 h
  have low := e.places.low; have ap := e.places.apart
  have wc : ⟨w.ctx, 96⟩ ∈ (given4 w d br dst src ev limit).wr v P := by simp [Huff4.Given.wr, given4]
  have wb : ⟨w.br, 192⟩ ∈ (given4 w d br dst src ev limit).wr v P := by simp [Huff4.Given.wr, given4]
  have wo : ⟨w.out, dst.data.size⟩ ∈ (given4 w d br dst src ev limit).wr v P := by simp [Huff4.Given.wr, given4]
  have ws : ⟨w.src, src.data.size⟩ ∈ (given4 w d br dst src ev limit).rd P := by simp [Huff4.Given.rd, given4]
  have l3 := low _ (List.mem_append_left _ ws)
  have l4 := low _ (List.mem_append_right _ wc); have l5 := low _ (List.mem_append_right _ wb); have l6 := low _ (List.mem_append_right _ wo)
  have pw := ap.1
  simp only [Huff4.Given.wr, given4, List.cons_append, List.nil_append, List.pairwise_cons, List.forall_mem_cons] at pw
  obtain ⟨⟨a1, a2, k1⟩, ⟨a3, k2⟩, k3, -⟩ := pw
  have a1 := (disj a1).ne; have a2 := (disj a2).ne; have a3 := (disj a3).ne
  have a4 := (disj (ap.2 _ wc _ ws)).ne; have a5 := (disj (ap.2 _ wb _ ws)).ne; have a6 := (disj (ap.2 _ wo _ ws)).ne
  have t1 := (disj (hd _ wc)).ne; have t2 := (disj (hd _ wb)).ne; have t3 := (disj (hd _ wo)).ne
  have hk : k ≤ limit.toInt.toNat := l.out.1
  have out4 : ∀ i : S, ev.toInt.toNat * i.n + k ≤ dst.data.size := fun i => by
    have := mul_le (a := ev.toInt.toNat) (S.lt i); omega
  -- A byte that is in none of the parts that it writes.
  have same : ∀ a : Addr, (∀ i : S, ¬ (w.out.toNat + ev.toInt.toNat * i.n ≤ a.toNat ∧ a.toNat < w.out.toNat + ev.toInt.toNat * i.n + k)) → ¬ (w.ctx.toNat + 40 ≤ a.toNat ∧ a.toNat < w.ctx.toNat + 48) →
      (∀ i : S, ¬ (w.br.toNat + 48 * i.n + 24 ≤ a.toNat ∧ a.toNat < w.br.toNat + 48 * i.n + 40)) → (∀ r ∈ stack (frame v) P, ¬ r.Contains a 1) → m' a = m a := by
    intro a h1 h2 h3 h4
    clear a1 a2 a3 a4 a5 a6 t1 t2 t3
    refine l.same a ?_
    rintro ⟨r, hr, q⟩
    rw [List.mem_append, List.mem_cons, List.mem_flatMap] at hr
    rcases hr with (rfl | hr) | ⟨i, -, hr⟩
    · simp only [Region.Contains, given4] at q; exact h2 (by bv_omega)
    · exact h4 r hr q
    · have := out4 i; have := S.lt i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have e : ((given4 w d br dst src ev limit).dst i 0).toNat = w.out.toNat + ev.toInt.toNat * i.n := by
          simp only [Huff4.Given.dst, given4]; generalize ev.toInt.toNat * i.n = t at *; bv_omega
        refine h1 i ?_; simp only [Region.Contains] at q; rw [← e]; generalize (given4 w d br dst src ev limit).dst i 0 = t at *; bv_omega
      · have e : ((given4 w d br dst src ev limit).rdr i 24).toNat = w.br.toNat + 48 * i.n + 24 := by
          simp only [Huff4.Given.rdr, given4]; bv_omega
        refine h3 i ?_; simp only [Region.Contains] at q; rw [show w.br.toNat + 48 * i.n + 40 = w.br.toNat + 48 * i.n + 24 + 16 from rfl, ← e]; generalize (given4 w d br dst src ev limit).rdr i 24 = t at *; bv_omega
  -- What is apart from the stack.
  have off_stack : ∀ (b : Addr) (n : Nat), (∀ r ∈ stack (frame v) P, r.Disjoint ⟨b, n⟩) → ∀ a : Addr, b.toNat ≤ a.toNat → a.toNat < b.toNat + n → ∀ r ∈ stack (frame v) P, ¬ r.Contains a 1 := by
    intro b n h a h1 h2 r hr q
    clear a1 a2 a3 a4 a5 a6 t1 t2 t3
    exact h r hr a q (by simp only [Region.Contains]; bv_omega)
  have ss := off_stack _ _ fun r hr => ap.2 r (List.mem_append_right _ hr) _ ws
  have st := off_stack _ _ fun r hr => hd r (List.mem_append_right _ hr)
  have sb := off_stack w.br 192 fun r hr a h1 h2 => k2 r hr a h2 h1
  have other : ∀ a : Addr, (a.toNat < w.out.toNat ∨ w.out.toNat + dst.data.size ≤ a.toNat) → (a.toNat < w.ctx.toNat ∨ w.ctx.toNat + 96 ≤ a.toNat) → (a.toNat < w.br.toNat ∨ w.br.toNat + 192 ≤ a.toNat) →
      (∀ r ∈ stack (frame v) P, ¬ r.Contains a 1) → m' a = m a := fun a h1 h2 h3 h4 => by
    clear a1 a2 a3 a4 a5 a6 t1 t2 t3
    exact
    same a (fun i => by have := out4 i; omega) (by omega) (fun i => by have := S.lt i; omega) h4
  let c' := readers w m' br
  have cj : ∀ j, j < 4 → c'.data[j]! = _ := fun j hj => readers_at hj
  let dst' : Slice UInt8 := slice m' w.out dst.data.size dst.size_lt
  have dl : dst'.data.size = dst.data.size := slice_size
  have dn : nb dst' = bn m' w.out dst.data.size := slice_bn
  have ds := size_lt dst
  have k4 : 4 * k ≤ 4 * dst.data.size := by omega
  have ki : (int m' (w.ctx + 40)).toInt = (4 * k : Nat) := int_num (k := 40) l.decoded (by omega)
  have others : Others4 w dst v P m m' := fun a ha => by
    clear a1 a2 a3 a4 a5 a6 t1 t2 t3
    refine same a (fun i q => ha ⟨_, .tail _ (.head _), ?_⟩) (fun q => ha ⟨_, .head _, ?_⟩) (fun i q => ha ⟨⟨rdAt w i.n 24, 16⟩, ?_, ?_⟩) fun r hr q => ha ⟨r, by simp [hr], q⟩
    · have := out4 i; simp only [Region.Contains]; bv_omega
    · simp only [Region.Contains]; bv_omega
    · exact .tail _ (.tail _ (List.mem_append_right _ (List.mem_map.2 ⟨i.n, List.mem_range.2 (S.lt i), rfl⟩)))
    · have := S.lt i; simp only [Region.Contains, rdAt]; bv_omega
  refine ⟨⟨⟨?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun x hx => ?_⟩, others⟩, ?_⟩
  · clear a1 a2 a3 t1 t2 t3
    rw [← h.src]; refine bn_same fun i hi => ?_
    have t : (w.src + BitVec.ofNat 64 i).toNat = w.src.toNat + i := by bv_omega
    exact other _ (by rw [t]; omega) (by rw [t]; omega) (by rw [t]; omega) (ss _ (by rw [t]; omega) (by rw [t]; omega))
  · rw [cj j hj]; rfl
  · rw [cj j hj]; rfl
  · rw [cj j hj]; rfl
  · rw [slice_size]; exact dn.symm
  · clear a1 a2 a3 a4 a5 a6
    rw [← h.tbl x hx]
    have := read_same (m := m) (m' := m') (a := w.tbl + BitVec.ofNat 64 (2 * x)) (w := 2) fun j hj => by
      have t : (w.tbl + BitVec.ofNat 64 (2 * x) + BitVec.ofNat 64 j).toNat = w.tbl.toNat + 2 * x + j := by bv_omega
      exact other _ (by rw [t]; omega) (by rw [t]; omega) (by rw [t]; omega) (st _ (by rw [t]; omega) (by rw [t]; omega))
    simpa only [Mem.readW, BitVec.setWidth_eq] using this
  · clear a1 a2 a3 a4 a5 a6 t1 t2 t3
    refine ⟨by simp [readers], fun j hj => by rw [cj j hj], k, by rw [ki]; omega, ?_⟩
    show Looped4 (tb d) (nb src) (rds br) (rds c') (nb dst) (nb dst') ev.toInt.toNat limit.toInt.toNat (from4 (nb src)) k
    have at_ : ∀ i : S, 8 * from4 (nb src) i.n + (rds br i.n).at = (given4 w d br dst src ev limit).p i := fun i => by
      have f : (rds br i.n).c ≤ 7 := (ask.streams i.n (S.lt i)).2.few
      simp only [Rd.at, Huff4.Given.p, given4]; dsimp only at f; omega
    refine ⟨⟨hk, by rw [nb_len, nb_len, dl]⟩, fun j hj x hx => ?_, fun j hj => ?_⟩
    · obtain ⟨i, rfl⟩ := S.of hj
      have := out4 i
      rw [dn, bn_get (by omega), at_ i, ← hN]
      have s := l.out.2 i x hx
      have b : sym (tb d) ((given4 w d br dst src ev limit).N m) ((given4 w d br dst src ev limit).p i) x < 256 := Nat.div_lt_of_lt_mul (hv.1.bits _ (peek_lt ..)).2.2
      rw [show m' (w.out + BitVec.ofNat 64 (ev.toInt.toNat * i.n + x)) = _ from s]; exact Nat.mod_eq_of_lt b
    · obtain ⟨i, rfl⟩ := S.of hj
      obtain ⟨p1, p2, p3⟩ := l.at' i
      refine ⟨o i, c i, by rw [nb_len]; exact p2, p3, by rw [at_ i, ← hN]; exact p1, ?_, ?_⟩
      · have q := congrArg BitVec.toNat (l.off i)
        rw [show rds c' i.n = rd c'.data[i.n]! from rfl, cj _ hj]
        refine Eq.trans q ?_
        have : from4 (nb src) i.n ≤ src.data.size := by have q : from4 (nb src) i.n + (nb (br.data[i.n]!).«in»).length ≤ (nb src).length := (ask.streams i.n hj).1.1; rw [nb_len (s := src)] at q; omega
        have p2 : o i + 8 ≤ src.data.size := p2
        have sl := size_lt src
        simp only [given4]
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := from4 _ _) (by omega), Nat.mod_eq_of_lt (a := o i) (by omega)]; omega
      · have q := congrArg BitVec.toNat (l.value i)
        rw [show rds c' i.n = rd c'.data[i.n]! from rfl, cj _ hj]
        refine Eq.trans q ?_
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_or, win_at (n := src.data.size) p2, show (m.read (given4 w d br dst src ev limit).src src.data.size).toNat = _ from hN]; rfl

/-- The contract can be kept: some result meets it. -/
theorem loop4_possible (ha : asked4 br dst ev limit src) : ∃ c dst' k, looped4 d br c dst dst' ev limit src k := by
  obtain ⟨b4, -, -, ask⟩ := ha
  let R (j : Nat) : bitReaderShifted := { br.data[j]! with value := UInt64.ofNat (scont (stream (nb src)) (from4 (nb src) j + (br.data[j]!).off.toNat) (br.data[j]!).bitsRead.toNat) }
  refine ⟨⟨((List.range 4).map R).toArray, by simp⟩, dst, 0, by simp, fun j hj => by simp [hj, R], 0, rfl, ⟨Nat.zero_le _, rfl⟩, fun _ _ j hj => absurd hj (Nat.not_lt_zero j), fun j hj => ?_⟩
  obtain ⟨a, f⟩ := ask.streams j hj
  have l : from4 (nb src) j + (nb (br.data[j]!).«in»).length ≤ (nb src).length := a.1
  have sl := size_lt src
  have fw : (br.data[j]!).off.toNat + 8 ≤ (nb (br.data[j]!).«in»).length := f.window
  have fc : (br.data[j]!).bitsRead.toNat ≤ 7 := f.few
  have w : from4 (nb src) j + (br.data[j]!).off.toNat + 8 ≤ (nb src).length := by omega
  rw [nb_len] at l w
  refine ⟨from4 (nb src) j + (br.data[j]!).off.toNat, (br.data[j]!).bitsRead.toNat, by rw [nb_len]; exact w, fc, ?_, ?_, ?_⟩
  · show _ = 8 * from4 (nb src) j + Rd.at _; simp only [Rd.at]; omega
  · simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, R]
    generalize from4 (nb src) j = z at *; omega
  · simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, R]
    exact Nat.mod_eq_of_lt (scont_lt ..)

/-- amd64, with BMI2 and without. -/
theorem loop4_amd64 (bmi2 : Bool) {v : VG.X86_64.State} (e : At4 (AMD64.kind bmi2) P v.mem w d br dst src ev limit) (h : Holds4 w v.mem d br dst src) (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log)
    (ha : asked4 br dst ev limit src) (rd : v.rd = (given4 w d br dst src ev limit).rd P) (wr : v.wr = (given4 w d br dst src ev limit).wr (AMD64.kind bmi2) P) (sp : (v.gpr .rsp).toNat + 56 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval (AMD64.huff4 bmi2 z) (fun t => ((Holds4 w t.mem d (readers w t.mem br) (slice t.mem w.out dst.data.size dst.size_lt) src ∧ Others4 w dst (AMD64.kind bmi2) P v.mem t.mem) ∧
      looped4 d br (readers w t.mem br) dst (slice t.mem w.out dst.data.size dst.size_lt) ev limit src (int t.mem (w.ctx + 40))) ∧
      t.gpr .rsp = v.gpr .rsp) (AMD64.huff4 bmi2 z .entry) v :=
  (AMD64.decompress4x_vg bmi2 (pre_of4 e h hv hz ha) rd wr sp).mono fun _ r => ⟨looped_of4 e h hv ha r.1, r.2⟩
/-- arm64 -/
theorem loop4_arm64 {v : VG.AArch64.State} (e : At4 .arm64 P v.mem w d br dst src ev limit) (h : Holds4 w v.mem d br dst src) (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log)
    (ha : asked4 br dst ev limit src) (rd : v.rd = (given4 w d br dst src ev limit).rd P) (wr : v.wr = (given4 w d br dst src ev limit).wr .arm64 P) (sp : v.sp.toNat + 72 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval (ARM64.huff4 z) (fun t => ((Holds4 w t.mem d (readers w t.mem br) (slice t.mem w.out dst.data.size dst.size_lt) src ∧ Others4 w dst .arm64 P v.mem t.mem) ∧
      looped4 d br (readers w t.mem br) dst (slice t.mem w.out dst.data.size dst.size_lt) ev limit src (int t.mem (w.ctx + 40))) ∧
      ARM64.Kept v t) (ARM64.huff4 z .entry) v :=
  (ARM64.decompress4x_vg (pre_of4 e h hv hz ha) rd wr sp).mono fun _ r => ⟨looped_of4 e h hv ha r.1, r.2⟩
end huffgo

/-! `At4`, `Holds4` and `asked4` can all be true, with the table of `Bridge/Huff1.lean` and four streams like the one there. -/
section
open huffgo
def exSrc4 : Slice UInt8 := ⟨#[16, 0, 16, 0, 16, 0] ++ Array.replicate 64 0xA5, by simp⟩
def exRd4 : Slice bitReaderShifted := ⟨Array.replicate 4 exRd, by simp⟩
def exOut4 : Slice UInt8 := ⟨Array.replicate 128 0, by simp⟩
def exMem4 : Mem := fun a =>
  let n := a.toNat
  let num (v : Nat) : BitVec 8 := BitVec.ofNat 8 (v / 256 ^ (n % 8))
  let j := (n - 0x3000) / 48; let k := (n - 0x3000) % 48
  if 0x4000 ≤ n ∧ n < 0x5000 then 1 else if 0x6006 ≤ n ∧ n < 0x6046 then 0xA5 else if n = 0x6000 ∨ n = 0x6002 ∨ n = 0x6004 then 16
  else if 0x3000 ≤ n ∧ n < 0x30C0 then if k < 8 then num (0x6006 + 16 * j) else if k = 24 then 8 else if 32 ≤ k ∧ k < 40 then num 0x5A5A5A5A5A5A5A50 else if k = 40 then 4 else 0
  else if n / 8 = 0x1000 / 8 then num 0x2000 else if n / 8 = 0x2000 / 8 then num 0x3000 else if n = 0x2008 then 63 else if n / 8 = 0x2010 / 8 then num 0x5000 else if n = 0x2018 then 32
  else if n / 8 = 0x2020 / 8 then num 0x4000 else if n / 8 = 0x2030 / 8 then num 0x5010 else if n / 8 = 0x2038 / 8 then num 0x6000
  else if 0x2040 ≤ n ∧ n < 0x2060 then num (0x600E + 2 * (n / 8 * 8 - 0x2040)) else 0
example (v : V) : At4 v 0x1000 exMem4 exAt exTab exRd4 exOut4 exSrc4 32 16 where
  arg := by decide +kernel
  ptrs := by decide +kernel
  peekBits := by decide +kernel
  dstEvery := by decide +kernel
  ip := by decide +kernel
  inp := by decide +kernel
  places := by cases v <;> exact Zstd.Fse.places_of (by decide +kernel)
  whole := by
    refine ⟨by decide +kernel, ?_⟩
    cases v <;> simp only [Huff4.Given.wr, stack, Huff4.frame, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, reduceIte, reduceCtorEq] <;>
      (repeat' apply And.intro) <;> apply apart_of <;> decide +kernel
example : Holds4 exAt exMem4 exTab exRd4 exOut4 exSrc4 where
  src := by decide +kernel
  off := by decide +kernel
  value := by decide +kernel
  bitsRead := by decide +kernel
  out := by decide +kernel
  tbl x hx := by
    have hx : x < 2048 := by simpa [exTab] using hx
    have e : (exTab.dt.single.data[x]!).entry.toNat = 257 := by simp [exTab, hx]
    have a : ∀ i, i < 32 → ∀ j, j < 64 → (exMem4.readW (exAt.tbl + BitVec.ofNat 64 (2 * (64 * i + j))) 16).toNat = 257 := by decide +kernel
    have := a (x / 64) (by omega) (x % 64) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this; rw [e]; exact this
example : asked4 exRd4 exOut4 32 16 exSrc4 := by
  refine ⟨by decide +kernel, by decide, by decide, fun i hi => ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩, by decide +kernel⟩ <;> revert i <;> decide +kernel
example : codes exTab := by
  intro x y hx hy _
  have r : ∀ x, x < 2 → (tb exTab).entry x = 257 := by decide +kernel
  exact (r y hy).trans (r x hx).symm
end
