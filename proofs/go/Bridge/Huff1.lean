import Bridge.Mem
import Zstd.AMD64.Huff1
import Zstd.ARM64.Huff1
import Zstd.Fse.Test
import huffgo.lemmas
/-! The contracts that go2lean trusts for the three `decompress1x_…main_loop_asm` are what the assembly does, on both processors: started with a decoder, a bit
reader and an output of go2lean's model in memory, a loop leaves there ones for which `looped` holds. Not proved: `At`, that `Decompress1X` sets the fields of the
context as it should, and that Go's objects are apart. -/
open Go2Lean Zstd Zstd.Asm Zstd.Huff Zstd.Huff1
open VG (Mem Addr Region InRegions)
namespace huffgo

/-- `n` bytes from `a`, as numbers. -/
def bn (m : Mem) (a : Addr) (n : Nat) : List Nat := (List.range n).map fun i => (m (a + BitVec.ofNat 64 i)).toNat
theorem bn_len {m a n} : (bn m a n).length = n := by simp [bn]
theorem bn_get {m a n i} (h : i < n) : (bn m a n).getD i 0 = (m (a + BitVec.ofNat 64 i)).toNat := by simp [bn, List.getD_eq_getElem?_getD, h]
theorem bn_same {m m' : Mem} {a n} (h : ∀ i, i < n → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bn m' a n = bn m a n :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]
theorem stream_bn (m : Mem) (n : Nat) : ∀ a, stream (bn m a n) = (m.read a n).toNat := by
  induction n with
  | zero => intro a; simp [bn, stream, Mem.read]
  | succ n ih =>
    intro a
    have e : (m.read (a + 1) n).toNat = le (flat m) (a.toNat + 1) n := read_le _ _ _ _ _ fun j _ => by
      simp only [flat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    rw [flat_read, le_succ, flat_at, ← e, ← ih]
    have h : (List.range n).map ((fun i => (m (a + BitVec.ofNat 64 i)).toNat) ∘ Nat.succ) = bn m (a + 1) n := List.map_congr_left fun i _ => by
      show (m (a + BitVec.ofNat 64 (i + 1))).toNat = _
      rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    rw [← h]
    simp only [bn, List.range_succ_eq_map, List.map_cons, List.map_map, stream, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

/-- Where the assembly finds what Go gives it. -/
structure Where where
  (ctx br tbl out src : Addr)

/-- The decoder `d`, the reader `b` and the output `dst` are in memory. -/
structure Holds (w : Where) (m : Mem) (d : Decoder) (b : bitReaderShifted) (dst : Slice UInt8) : Prop where
  src : bn m w.src b.«in».data.size = nb b.«in»
  off : (m.readW (w.br + 24) 64).toNat = b.off.toNat
  value : (m.readW (w.br + 32) 64).toNat = b.value.toNat
  bitsRead : (m (w.br + 40)).toNat = b.bitsRead.toNat
  out : bn m w.out dst.data.size = nb dst
  tbl : ∀ x, x < d.dt.single.data.size → (m.readW (w.tbl + BitVec.ofNat 64 (2 * x)) 16).toNat = (d.dt.single.data[x]!).entry.toNat

/-- What the assembly's contract calls these. -/
def given (w : Where) (d : Decoder) (b : bitReaderShifted) (dst : Slice UInt8) : Given :=
  ⟨w.ctx, w.br, w.tbl, w.out, w.src, b.«in».data.size, dst.data.size, tb d, b.off.toNat, b.bitsRead.toNat⟩

/-- What `Decompress1X` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. `places` takes the table to have only the
entries that `actualTableLog` says, and `whole` says it of all. -/
structure At (P : Addr) (m : Mem) (w : Where) (d : Decoder) (b : bitReaderShifted) (dst : Slice UInt8) : Prop where
  arg : m.readW P 64 = w.ctx
  ptrs : m.readW w.ctx 64 = w.br ∧ m.readW (w.ctx + 16) 64 = w.out ∧ m.readW (w.ctx + 32) 64 = w.tbl ∧ m.readW (w.ctx + 48) 64 = w.src ∧
    m.readW (w.ctx + 56) 64 = w.src + BitVec.ofNat 64 b.off.toNat ∧ m.readW w.br 64 = w.src
  peekBits : (m (w.ctx + 8)).toNat = 64 - d.actualTableLog.toNat
  outCap : (m.readW (w.ctx + 24) 64).toNat = dst.data.size
  places : Places ((given w d b dst).rd P) (given w d b dst).wr
  whole : 2 * d.dt.single.data.size + w.tbl.toNat < 2 ^ 48 ∧ ∀ r ∈ (given w d b dst).wr, r.Disjoint ⟨w.tbl, 2 * d.dt.single.data.size⟩

variable {P : Addr} {m m' : Mem} {w : Where} {d : Decoder} {b : bitReaderShifted} {dst : Slice UInt8} {z : Z}
theorem N_eq (h : Holds w m d b dst) : (given w d b dst).N m = stream (nb b.«in») := by
  rw [← h.src, stream_bn]; rfl
theorem tb_entry (hv : valid d) {x : Nat} (hx : x < 2 ^ d.actualTableLog.toNat) : x < d.dt.single.data.size ∧ (tb d).entry x = (d.dt.single.data[x]!).entry.toNat := by
  have l : x < d.dt.single.data.size := by
    have := hv.2; have h1 := hv.1.log.2; dsimp only at h1
    have : 2 ^ d.actualTableLog.toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) h1
    omega
  exact ⟨l, by simp [List.getD_eq_getElem?_getD, l]⟩

theorem pre_of (e : At P m w d b dst) (h : Holds w m d b dst) (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log) (hf : full b b.«in») : Pre (given w d b dst) z P m := by
  have f := hf.2
  have hw := f.window; rw [nb_len] at hw; dsimp only at hw
  refine ⟨hv.1, hz, e.arg, e.ptrs, e.peekBits, e.outCap, BitVec.eq_of_toNat_eq ?_, h.bitsRead, ⟨hw, f.few⟩, fun x hx => ?_, e.places⟩
  · refine h.value.trans (Eq.trans ?_ (cont_at (n := b.«in».data.size) hw).symm)
    have := f.toOk.cont
    rw [show (m.read (given w d b dst).src b.«in».data.size).toNat = stream (nb b.«in») from N_eq h]; exact this
  · have := tb_entry hv hx
    exact (h.tbl x this.1).trans this.2.symm

/-- What a loop leaves in memory are values of the model. -/
theorem looped_of (e : At P m w d b dst) (h : Holds w m d b dst) (hv : valid d) (hf : full b b.«in») (p : Post (given w d b dst) z m m') :
    ∃ (c : bitReaderShifted) (dst' : Slice UInt8) (k : Int64), Holds w m' d c dst' ∧ (m'.readW (w.ctx + 40) 64).toInt = k.toInt ∧ eq c.«in» b.«in» ∧ looped d b c dst dst' k := by
  obtain ⟨k, o, c, l⟩ := p; obtain ⟨hs, ha⟩ := e.whole
  have hN := N_eq h
  have low := e.places.low
  simp only [given, Given.rd, Given.wr, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at low
  obtain ⟨-, -, l3, l4, l5, l6⟩ := low
  have ap := e.places.apart
  simp only [given, Given.rd, Given.wr, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, List.Pairwise.nil] at ap ha
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, ⟨-, -, a4⟩, ⟨-, -, a5⟩, ⟨-, -, a6⟩⟩ := ap
  obtain ⟨t1, t2, t3⟩ := ha
  have a1 := (disj a1).ne; have a2 := (disj a2).ne; have a3 := (disj a3).ne; have a4 := (disj a4).ne; have a5 := (disj a5).ne; have a6 := (disj a6).ne
  have t1 := (disj t1).ne; have t2 := (disj t2).ne; have t3 := (disj t3).ne
  have hk : k ≤ dst.data.size := l.out.1
  have hw := hf.2.window; rw [nb_len] at hw; dsimp only at hw
  have ow : o + 8 ≤ b.«in».data.size := l.at'.2.1
  have cw : c ≤ 7 := l.at'.2.2
  -- A byte that is in none of the three parts that it writes.
  have same : ∀ a : Addr, ¬ (w.out.toNat ≤ a.toNat ∧ a.toNat < w.out.toNat + k) → ¬ (w.ctx.toNat + 40 ≤ a.toNat ∧ a.toNat < w.ctx.toNat + 48) →
      ¬ (w.br.toNat + 24 ≤ a.toNat ∧ a.toNat < w.br.toNat + 41) → m' a = m a := by
    intro a h1 h2 h3
    refine l.same a ?_
    rintro ⟨r, hr, q⟩
    simp only [given, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only [Region.Contains] at q
    · exact h1 (by bv_omega)
    · exact h2 (by bv_omega)
    · exact h3 (by bv_omega)
  let c' : bitReaderShifted := { «in» := b.«in», off := ⟨BitVec.ofNat 64 o⟩, value := ⟨m'.readW (w.br + 32) 64⟩, bitsRead := ⟨BitVec.ofNat 8 c⟩ }
  have co : c'.off.toNat = o := by have := size_lt b.«in»; exact Nat.mod_eq_of_lt (by omega)
  have cb : c'.bitsRead.toNat = c := Nat.mod_eq_of_lt (by omega)
  let dst' : Slice UInt8 := ⟨((List.range dst.data.size).map fun i => (⟨m' (w.out + BitVec.ofNat 64 i)⟩ : UInt8)).toArray, by simpa using dst.size_lt⟩
  have dl : dst'.data.size = dst.data.size := by simp [dst']
  have dn : nb dst' = bn m' w.out dst.data.size := by simp [dst', nb, bn]
  have ki : (Int64.ofNat k).toInt = k := Int64.toInt_ofNat_of_lt (by omega)
  refine ⟨c', dst', Int64.ofNat k, ⟨?_, ?_, rfl, ?_, ?_, fun x hx => ?_⟩, ?_, rfl, ?_, ?_⟩
  · rw [← h.src]; refine bn_same fun i hi => ?_
    have hi : i < b.«in».data.size := hi
    have : (w.src + BitVec.ofNat 64 i).toNat = w.src.toNat + i := by bv_omega
    apply same <;> rw [this] <;> omega
  · rw [co]; exact l.off
  · rw [cb]; exact l.bitsRead
  · rw [dl]; exact dn.symm
  · rw [← h.tbl x hx]
    have := read_same (m := m) (m' := m') (a := w.tbl + BitVec.ofNat 64 (2 * x)) (w := 2) fun j hj => by
      have : (w.tbl + BitVec.ofNat 64 (2 * x) + BitVec.ofNat 64 j).toNat = w.tbl.toNat + 2 * x + j := by bv_omega
      apply same <;> rw [this] <;> omega
    simpa only [Mem.readW, BitVec.setWidth_eq] using this
  · rw [ki]
    have := l.decoded
    rw [BitVec.toInt_eq_toNat_cond, show (m'.readW (w.ctx + 40) 64).toNat = k from this, ite_eq_left (by omega)]
  · rw [ki]; exact Int.natCast_nonneg k
  · rw [ki, Int.toNat_natCast]
    show Looped (tb d) (nb b.«in») (rd b) (rd c') (nb dst) (nb dst') k
    refine ⟨⟨by rw [nb_len]; exact hk, by rw [nb_len, nb_len, dl]⟩, fun i hi => ?_, fun i hi => ?_, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [dn, bn_get (by omega)]
      have s := l.out.2 i hi
      have : sym (tb d) (stream (nb b.«in»)) (rd b).at i < 256 := by
        have := (hv.1.bits _ (peek_lt (N := stream (nb b.«in»)) (p := pos (tb d) (stream (nb b.«in»)) (rd b).at i))).2.2
        exact Nat.div_lt_of_lt_mul this
      rw [show m' (w.out + BitVec.ofNat 64 i) = _ from s, hN]; exact Nat.mod_eq_of_lt this
    · by_cases q : i < dst.data.size
      · rw [dn, bn_get q, ← h.out, bn_get q]
        have : (w.out + BitVec.ofNat 64 i).toNat = w.out.toNat + i := by bv_omega
        refine congrArg _ (same _ ?_ ?_ ?_) <;> rw [this] <;> omega
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [nb_len, dl]; omega), List.getElem?_eq_none (by rw [nb_len]; omega)]
    · rw [nb_len]; dsimp only; rw [co]; omega
    · dsimp only; rw [cb]; omega
    · dsimp only; rw [co, cb]
      have v := congrArg BitVec.toNat l.value
      rw [show (given w d b dst).src = w.src from rfl, cont_at (n := b.«in».data.size) ow, show (m.read w.src b.«in».data.size).toNat = stream (nb b.«in») from hN] at v
      exact v
    · rw [nb_len]; dsimp only; rw [co]; exact ow
    · dsimp only; rw [cb]; exact cw
    · have := l.at'.1
      rw [hN] at this
      simp only [Rd.at, co, cb]; exact this

/-- The contract can be kept: some result meets it. -/
theorem loop_possible (hf : full b b.«in») : ∃ c dst' k, eq c.«in» b.«in» ∧ looped d b c dst dst' k :=
  ⟨b, dst, 0, rfl, Int.le_refl 0, ⟨Nat.zero_le _, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, hf.2, rfl⟩

/-- amd64, with BMI2 and without. -/
theorem loop_amd64 (bmi2 : Bool) {v : VG.X86_64.State} (e : At P v.mem w d b dst) (h : Holds w v.mem d b dst) (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log) (hf : full b b.«in»)
    (rd : v.rd = (given w d b dst).rd P) (wr : v.wr = (given w d b dst).wr) (sp : (v.gpr .rsp).toNat + 8 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval (AMD64.huff1 bmi2 z) (fun t => (∃ c dst' k, Holds w t.mem d c dst' ∧ (t.mem.readW (w.ctx + 40) 64).toInt = k.toInt ∧ eq c.«in» b.«in» ∧
      looped d b c dst dst' k) ∧ t.gpr .rsp = v.gpr .rsp) (AMD64.huff1 bmi2 z .entry) v :=
  (AMD64.decompress1x_vg bmi2 (pre_of e h hv hz hf) rd wr sp).mono fun _ r => ⟨looped_of e h hv hf r.1, r.2⟩
/-- arm64 -/
theorem loop_arm64 {v : VG.AArch64.State} (e : At P v.mem w d b dst) (h : Holds w v.mem d b dst) (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log) (hf : full b b.«in»)
    (rd : v.rd = (given w d b dst).rd P) (wr : v.wr = (given w d b dst).wr) (sp : v.sp.toNat + 8 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval (ARM64.huff1 z) (fun t => (∃ c dst' k, Holds w t.mem d c dst' ∧ (t.mem.readW (w.ctx + 40) 64).toInt = k.toInt ∧ eq c.«in» b.«in» ∧
      looped d b c dst dst' k) ∧ ARM64.Kept v t) (ARM64.huff1 z .entry) v :=
  (ARM64.decompress1x_vg (pre_of e h hv hz hf) rd wr sp).mono fun _ r => ⟨looped_of e h hv hf r.1, r.2⟩
end huffgo

/-! `At`, `Holds`, `valid` and `full` can all be true: a table of 2048 equal entries, one bit for the symbol 1, and a stream of 16 bytes. Without this, the theorems could
be about nothing. -/
section
open huffgo
def exTab : Decoder := { dt := { single := ⟨Array.replicate 2048 { entry := 0x0101 }, by simp⟩ }, actualTableLog := 1 }
def exRd : bitReaderShifted := { «in» := ⟨Array.replicate 16 0xA5, by simp⟩, off := 8, value := 0x5A5A5A5A5A5A5A50, bitsRead := 4 }
def exOut : Slice UInt8 := ⟨Array.replicate 32 0, by simp⟩
def exAt : Where := ⟨0x2000, 0x3000, 0x4000, 0x5000, 0x6000⟩
def exMem1 : Mem := fun a =>
  let n := a.toNat
  let num (v : Nat) : BitVec 8 := BitVec.ofNat 8 (v / 256 ^ (n % 8))
  if 0x4000 ≤ n ∧ n < 0x5000 then 1 else if 0x6000 ≤ n ∧ n < 0x6010 then 0xA5
  else if n / 8 = 0x1000 / 8 then num 0x2000 else if n / 8 = 0x2000 / 8 then num 0x3000 else if n = 0x2008 then 63
  else if n / 8 = 0x2010 / 8 then num 0x5000 else if n / 8 = 0x2018 / 8 then num 32 else if n / 8 = 0x2020 / 8 then num 0x4000
  else if n / 8 = 0x2030 / 8 then num 0x6000 else if n / 8 = 0x2038 / 8 then num 0x6008
  else if n / 8 = 0x3000 / 8 then num 0x6000 else if n / 8 = 0x3018 / 8 then num 8 else if n / 8 = 0x3020 / 8 then num 0x5A5A5A5A5A5A5A50 else if n = 0x3028 then 4 else 0
example : At 0x1000 exMem1 exAt exTab exRd exOut where
  arg := by decide +kernel
  ptrs := by decide +kernel
  peekBits := by decide +kernel
  outCap := by decide +kernel
  places := Zstd.Fse.places_of (by decide +kernel)
  whole := by
    refine ⟨by decide +kernel, ?_⟩
    simp only [Given.wr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> apply apart_of <;> decide +kernel
example : Holds exAt exMem1 exTab exRd exOut where
  src := by decide +kernel
  off := by decide +kernel
  value := by decide +kernel
  bitsRead := by decide +kernel
  out := by decide +kernel
  tbl x hx := by
    have hx : x < 2048 := by simpa [exTab] using hx
    have e : (exTab.dt.single.data[x]!).entry.toNat = 257 := by simp [exTab, hx]
    have a : ∀ i, i < 32 → ∀ j, j < 64 → (exMem1.readW (exAt.tbl + BitVec.ofNat 64 (2 * (64 * i + j))) 16).toNat = 257 := by decide +kernel
    have := a (x / 64) (by omega) (x % 64) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this; rw [e]; exact this
example : valid exTab := by
  refine ⟨⟨by decide, fun x hx => ?_⟩, by simp [exTab]⟩
  have hx : x < 2 := hx
  have r : ∀ n (y : dEntrySingle), x < n → ((Array.replicate n y).toList.map (·.entry.toNat)).getD x 0 = y.entry.toNat := by
    intro n y h; simp [List.getD_eq_getElem?_getD, h]
  have e : (exTab.dt.single.data.toList.map (·.entry.toNat)).getD x 0 = 257 := r 2048 _ (by omega)
  show 1 ≤ List.getD _ x 0 % 256 ∧ List.getD _ x 0 % 256 ≤ 1 ∧ List.getD _ x 0 < 65536
  rw [e]; decide
example : full exRd exRd.«in» := ⟨rfl, ⟨⟨by decide +kernel, by decide, by decide +kernel⟩, by decide +kernel, by decide⟩⟩
end
