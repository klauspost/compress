import Zstd.Call
import Zstd.Huff4.Entry
import Zstd.Huff4.Contract
/-! `Pre` of `Huff4/Contract.lean` as the regions of the proof's machine, a run of a loop there, and what that leaves as `Post`. -/
namespace Zstd.Huff4
open Zstd.Asm Zstd.Huff
open VG (Mem Addr Region InRegions)

/-- The regions of `Given`. -/
@[reducible] def reg (g : Given) : K → Region
  | .k0 => ⟨g.ctx, 96⟩ | .k1 => ⟨g.br, 192⟩ | .k2 => ⟨g.tbl, 2 * 2 ^ g.T.L⟩ | .k3 => ⟨g.out, g.cap⟩ | .k4 => ⟨g.src, g.n⟩ | _ => ⟨0, 0⟩
@[reducible] def world (g : Given) : World := .of (reg g) [.k0, .k1, .k3] fun _ => g.ctx.toNat
/-- One argument and no result, above the saved registers and the frame. -/
def lay (v : V) : Lay := ⟨1, 0, (frame v).1, (frame v).2, 0, none⟩

variable {g : Given} {P : Addr} {mem : Mem} {z : Z} {v : V}
theorem Pre.fixed (h : Pre g z v P mem) (sp : (lay v).sp ≤ P.toNat) : Fixed (world g) (lay v) P.toNat (g.rd P) (g.wr v P) :=
  fixed_of (rk := [.k2, .k4]) h.places rfl (by cases v <;> rfl) (fun k => by cases k <;> simp) (by decide) (by cases v <;> decide) sp

theorem word {a : Addr} (X : g.src.toNat + g.n < 281474976710656) {o : Nat} (ho : o + 8 ≤ g.n) (e : a = g.src + BitVec.ofNat 64 o) :
    (mem.readW a 64).toNat = win (g.N mem) o := by
  rw [e, flat64, show (g.src + BitVec.ofNat 64 o).toNat = g.src.toNat + o by bv_omega, le_win ho, Given.N, flat_read]
theorem rdr_nat (X : g.br.toNat + 192 < 281474976710656) (i : S) {d : Nat} (h : d < 48) : (g.rdr i d).toNat = g.br.toNat + (48 * i.n + d) := by
  cases i <;> simp only [Given.rdr, S.n] <;> bv_omega
theorem dst_nat (X : g.out.toNat + g.cap < 281474976710656) (r : g.limit ≤ g.every ∧ 3 * g.every + g.limit ≤ g.cap) (i : S) {d : Nat} (h : d ≤ g.limit) :
    (g.dst i d).toNat = g.out.toNat + g.every * i.n + d := by
  cases i <;> simp only [Given.dst, S.n] <;> bv_omega

/-- What a run leaves in the proof's machine. -/
def Done (g : Given) (z : Z) (mem : Mem) (u : St) : Prop :=
  ∃ k o c, Fin (world g) g.T z (g.N mem) g.n g.every g.limit g.p g.st (flat mem) (flat mem) (flat mem) k o c u
/-- **What the architectures' theorems come from.** -/
theorem Pre.run (h : Pre g z v P mem) (sp : (lay v).sp ≤ P.toNat) :
    (∀ i, i < (lay v).args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code v z) (world g) (Done g z mem) (code v z .entry) s := by
  have X := h.fixed sp
  have pr : ∀ {a : Addr} {b : BitVec 64}, mem.readW a 64 = b → le (flat mem) a.toNat 8 = b.toNat := fun e => by rw [← flat64, e]
  have lc : g.ctx.toNat + 96 < 281474976710656 := X.hi .k0
  have lb : g.br.toNat + 192 < 281474976710656 := X.hi .k1
  have lt : g.tbl.toNat + 2 * 2 ^ g.T.L < 281474976710656 := X.hi .k2
  have lo : g.out.toNat + g.cap < 281474976710656 := X.hi .k3
  have ls : g.src.toNat + g.n < 281474976710656 := X.hi .k4
  obtain ⟨p1, p3, p2, p5, p6⟩ := h.ptrs
  obtain ⟨q1, q2⟩ := h.room
  have p1 := pr p1; have p2 := pr p2; have p3 := pr p3; have p5 := pr p5; have p6 := pr p6
  have k1 := h.peekBits; have k2 := h.dstEvery
  rw [show (g.ctx + 16).toNat = g.ctx.toNat + 16 by bv_omega] at p3
  rw [show (g.ctx + 32).toNat = g.ctx.toNat + 32 by bv_omega] at p2
  rw [show (g.ctx + 48).toNat = g.ctx.toNat + 48 by bv_omega, show (g.out + BitVec.ofNat 64 g.limit).toNat = g.out.toNat + g.limit by bv_omega] at p5
  rw [show (g.ctx + 56).toNat = g.ctx.toNat + 56 by bv_omega] at p6
  rw [flat8, show (g.ctx + 8).toNat = g.ctx.toNat + 8 by bv_omega] at k1
  rw [flat64, show (g.ctx + 24).toNat = g.ctx.toNat + 24 by bv_omega] at k2
  have sr : ∀ {x : Nat}, x ≤ g.n → (g.src + BitVec.ofNat 64 x).toNat = g.src.toNat + x := fun h => by bv_omega
  refine ⟨fun i hi => ?_, fun s hs => ?_⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [show BitVec.ofNat 64 (P.toNat + 8 * 0) = P by bv_omega, flat_read]; exact pr h.arg
  · refine entry (o := g.o) (c := g.c) (st := g.st) (M2 := flat mem) (M4 := flat mem) (cap := g.cap) (n := g.n)
      ⟨h.valid, h.log, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, X.hi, fun x hx => ?_, flat_read .., q1, q2⟩ ⟨rfl, p1, p3, p5, p6, fun i => ?_⟩
      ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => (h.place i).1, fun i => (h.place i).2.1⟩ k1 k2 p2
      (fun k o c u f => ⟨k, o, c, f⟩) s (congrFun hs .k0) (congrFun hs .k1) (congrFun hs .k2) (congrFun hs .k3) (congrFun hs .k4)
    · have e := h.table x hx
      rw [flat16, show (g.tbl + BitVec.ofNat 64 (2 * x)).toNat = g.tbl.toNat + 2 * x by bv_omega] at e; exact e
    · have e := pr (h.inp i); rw [rdr_nat lb i (by decide), sr (h.place i).2.2] at e; exact e
    · have e := pr (h.ip i)
      rw [show (g.ctx + BitVec.ofNat 64 (64 + 8 * i.n)).toNat = g.ctx.toNat + (64 + 8 * i.n) by cases i <;> simp only [S.n] <;> bv_omega, sr (by have := (h.place i).1; omega)] at e
      exact e
    · have e := pr (h.value i)
      rw [rdr_nat lb i (by decide), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, word ls (h.place i).1 rfl] at e; exact e
    · have e := h.bitsRead i; rw [flat8, rdr_nat lb i (by decide)] at e; exact e

theorem Pre.post (h : Pre g z v P mem) (sp : (lay v).sp ≤ P.toNat) {mem' : Mem} {u : St} (f : Done g z mem u)
    {sl : Nat → Nat} (r : MRel (world g) (lay v) P.toNat mem mem' u.mem u.rt sl) : Post g z v P mem mem' := by
  obtain ⟨k, o, c, f⟩ := f
  refine ⟨k, o, c, ?_⟩
  have X := h.fixed sp
  have lc : g.ctx.toNat + 96 < 281474976710656 := X.hi .k0
  have lb : g.br.toNat + 192 < 281474976710656 := X.hi .k1
  have lo : g.out.toNat + g.cap < 281474976710656 := X.hi .k3
  have ls : g.src.toNat + g.n < 281474976710656 := X.hi .k4
  have q := h.room; have room := f.room
  have m0 : u.m0 = put (flat mem) (g.ctx.toNat + 40) 8 (byteOf (k * 4)) := f.m0
  have w : ∀ {j a n w}, (a : Addr).toNat = n → Rd (world g) j n w → 0 < w → (mem'.read a w).toNat = le (u.mem j) n w := fun e o p => (r.ld X e o p).2
  have at0 : ∀ {a : Addr}, g.ctx.toNat ≤ a.toNat → a.toNat < g.ctx.toNat + 96 → u.m0 a.toNat = mem' a := fun {a} => r.bytes .k0 a
  have at1 : ∀ {a : Addr}, g.br.toNat ≤ a.toNat → a.toNat < g.br.toNat + 192 → u.m1 a.toNat = mem' a := fun {a} => r.bytes .k1 a
  have at3 : ∀ {a : Addr}, g.out.toNat ≤ a.toNat → a.toNat < g.out.toNat + g.cap → u.m3 a.toNat = mem' a := fun {a} => r.bytes .k3 a
  have fl : ∀ a : Addr, flat mem a.toNat = mem a := fun a => by simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have rd : ∀ (i : S) (d : Nat), d ≤ 40 → (mem'.readW (g.rdr i d) 64).toNat = le u.m1 (g.br.toNat + 48 * i.n + d) 8 := fun i d hd => by
    simp only [Mem.readW, BitVec.setWidth_eq]
    refine w (j := .k1) (by rw [rdr_nat lb i (by omega)]; omega) ?_ (by decide)
    cases i <;> simp only [Rd, world, S.n] <;> omega
  refine ⟨⟨room, fun i j hj => ?_⟩, ?_, fun i => ⟨f.at' i, f.ol i, f.cl i⟩, fun i => ?_, fun i => ?_, f.stop, fun a ha => ?_⟩
  · have e := dst_nat lo q i (d := j) (by omega)
    have := inside (i := i) (a := j) q.2 (by omega)
    rw [← at3 (by omega) (by omega), e]; exact f.out i j hj
  · simp only [Mem.readW, BitVec.setWidth_eq]
    refine (w (j := .k0) (n := g.ctx.toNat + 40) (by bv_omega) (by simp only [Rd, world]; omega) (by decide)).trans ?_
    show le u.m0 _ _ = _; rw [m0, Nat.mul_comm]; exact le_put (by omega)
  · refine BitVec.eq_of_toNat_eq ((rd i 24 (by decide)).trans ((f.ro i).trans ?_))
    have := f.ol i; have := (h.place i).2.2
    simp only [off]; bv_omega
  · refine BitVec.eq_of_toNat_eq ((rd i 32 (by decide)).trans ((f.rv i).trans ?_))
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_or, word ls (f.ol i) rfl]; rfl
  · have n : ∀ {b : Addr} {n : Nat}, ⟨b, n⟩ ∈ (⟨g.ctx + 40, 8⟩ :: stack (frame v) P ++ [S.s0, .s1, .s2, .s3].flatMap fun i => [⟨g.dst i 0, k⟩, ⟨g.rdr i 24, 16⟩] : List Region) →
        b.toNat + n < 281474976710656 → ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) :=
      fun m l c => ha ⟨_, m, by simp only [Region.Contains]; bv_omega⟩
    have n1 := n (b := g.ctx + 40) (n := 8) (by simp) (by bv_omega)
    rw [show (g.ctx + 40).toNat = g.ctx.toNat + 40 by bv_omega] at n1
    have mem4 : ∀ i : S, i ∈ [S.s0, .s1, .s2, .s3] := fun i => by cases i <;> decide
    have n2 : ∀ i : S, ¬ (g.out.toNat + g.every * i.n ≤ a.toNat ∧ a.toNat < g.out.toNat + g.every * i.n + k) := fun i => by
      have e := dst_nat lo q i (d := 0) (Nat.zero_le _)
      have b : g.every * i.n + k ≤ g.cap := by cases i <;> simp only [S.n] <;> omega
      have := n (b := g.dst i 0) (n := k) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, mem4 i, by simp⟩)) (by omega)
      rwa [e] at this
    have n3 : ∀ i : S, ¬ (g.br.toNat + (48 * i.n + 24) ≤ a.toNat ∧ a.toNat < g.br.toNat + (48 * i.n + 24) + 16) := fun i => by
      have e := rdr_nat lb i (d := 24) (by decide)
      have := n (b := g.rdr i 24) (n := 16) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, mem4 i, by simp⟩)) (by cases i <;> simp only [S.n] at e <;> omega)
      rwa [e] at this
    by_cases c0 : g.ctx.toNat ≤ a.toNat ∧ a.toNat < g.ctx.toNat + 96
    · rw [← at0 c0.1 c0.2, m0, ← fl a]; simp only [put]; rw [ite_eq_right (by omega)]
    by_cases c1 : g.br.toNat ≤ a.toNat ∧ a.toNat < g.br.toNat + 192
    · rw [← at1 c1.1 c1.2, ← fl a]; exact f.m1 _ fun i => by have := n3 i; simp only [world]; omega
    by_cases c3 : g.out.toNat ≤ a.toNat ∧ a.toNat < g.out.toNat + g.cap
    · have q := f.rest (a.toNat - g.out.toNat) (fun i => by have := n2 i; omega)
      rw [show (world g).base .k3 + (a.toNat - g.out.toNat) = a.toNat by simp only [world]; omega] at q
      rw [← at3 c3.1 c3.2, q, fl]
    refine r.same a (fun j w => ?_) (by simp only [lay]; omega) (not_frame X ha fun r h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
    cases j <;> first | exact absurd w Bool.false_ne_true | exact c0 | exact c1 | exact c3
end Zstd.Huff4
