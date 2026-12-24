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
  have lc : g.ctx.toNat + 96 < 281474976710656 := X.hi .k0
  have lb : g.br.toNat + 192 < 281474976710656 := X.hi .k1
  have lo : g.out.toNat + g.cap < 281474976710656 := X.hi .k3
  have ls : g.src.toNat + g.n < 281474976710656 := X.hi .k4
  obtain ⟨p1, p3, p2, p5, p6⟩ := h.ptrs
  obtain ⟨q1, q2⟩ := h.room
  have sr : ∀ {x : Nat}, x ≤ g.n → (g.src + BitVec.ofNat 64 x).toNat = g.src.toNat + x := fun h => by bv_omega
  refine ⟨arg_ok h.arg, fun s hs => ?_⟩
  refine entry (o := g.o) (c := g.c) (st := g.st) (M2 := flat mem) (M4 := flat mem) (cap := g.cap) (n := g.n)
    ⟨h.valid, h.log, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, X.hi, fun x hx => (at16 ..).symm.trans (h.table x hx), flat_read .., q1, q2⟩
    ⟨rfl, read_of p1, read_at p3, (read_at p5).trans (by show _ = g.out.toNat + g.limit; bv_omega), read_at p6, fun i => ?_⟩
    ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => (h.place i).1, fun i => (h.place i).2.1⟩ ((at8 mem g.ctx 8).symm.trans h.peekBits) ((at64 mem g.ctx 24).symm.trans h.dstEvery) (read_at p2)
    (fun k o c u f => ⟨k, o, c, f⟩) s (congrFun hs .k0) (congrFun hs .k1) (congrFun hs .k2) (congrFun hs .k3) (congrFun hs .k4)
  · have e := read_of (h.inp i); rw [rdr_nat lb i (by decide), sr (h.place i).2.2] at e; exact e
  · exact (read_at (h.ip i)).trans (sr (by have := (h.place i).1; omega))
  · have e := (read_of (h.value i)).trans (cont_at (h.place i).1); rw [rdr_nat lb i (by decide)] at e; exact e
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
  have rd : ∀ (i : S) (d : Nat), d ≤ 40 → (mem'.readW (g.rdr i d) 64).toNat = le u.m1 (g.br.toNat + 48 * i.n + d) 8 := fun i d hd => by
    refine (r.num X .k1 (a := g.br) rfl (d := 48 * i.n + d) (by cases i <;> simp only [world, S.n] <;> omega)).trans ?_
    rw [← Nat.add_assoc]
  refine ⟨⟨room, fun i j hj => ?_⟩, ?_, fun i => ⟨f.at' i, f.ol i, f.cl i⟩, fun i => ?_, fun i => ?_, f.stop, fun a ha => ?_⟩
  · refine (r.byte X .k3 (a := g.out) rfl (d := g.every * i.n + j) (inside q.2 (by omega))).trans ?_
    rw [← Nat.add_assoc]; exact f.out i j hj
  · refine (r.num X .k0 (a := g.ctx) rfl (d := 40) (Nat.le_of_ble_eq_true rfl)).trans ?_
    show le u.m0 _ _ = _; rw [m0, Nat.mul_comm]; exact le_put (by omega)
  · refine BitVec.eq_of_toNat_eq ((rd i 24 (by decide)).trans ((f.ro i).trans ?_))
    have := f.ol i; have := (h.place i).2.2
    simp only [off]; bv_omega
  · refine BitVec.eq_of_toNat_eq ((rd i 32 (by decide)).trans ((f.rv i).trans ?_))
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_or, win_at (f.ol i)]; rfl
  · have n1 := out_at ha (b := g.ctx) (d := 40) (n := 8) (by simp) (by omega)
    have mem4 : ∀ i : S, i ∈ [S.s0, .s1, .s2, .s3] := fun i => by cases i <;> decide
    have n2 : ∀ i : S, ¬ (g.out.toNat + g.every * i.n ≤ a.toNat ∧ a.toNat < g.out.toNat + g.every * i.n + k) := fun i => by
      have e := dst_nat lo q i (d := 0) (Nat.zero_le _)
      have b : g.every * i.n + k ≤ g.cap := by cases i <;> simp only [S.n] <;> omega
      have := out_of ha (b := g.dst i 0) (n := k) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, mem4 i, by simp⟩)) (by omega)
      rwa [e] at this
    have n3 : ∀ i : S, ¬ (g.br.toNat + (48 * i.n + 24) ≤ a.toNat ∧ a.toNat < g.br.toNat + (48 * i.n + 24) + 16) := fun i => by
      have e := rdr_nat lb i (d := 24) (by decide)
      have := out_of ha (b := g.rdr i 24) (n := 16) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, mem4 i, by simp⟩)) (by cases i <;> simp only [S.n] at e <;> omega)
      rwa [e] at this
    refine r.kept (fun j w l _ => ?_) (by simp only [lay]; omega) (not_frame X ha fun r h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
    cases j <;> first | exact absurd w Bool.false_ne_true | skip
    · show u.m0 _ = _; rw [m0]; simp only [put]; rw [ite_eq_right (by omega)]
    · exact f.m1 _ fun i => by have := n3 i; simp only [world]; omega
    · have l : g.out.toNat ≤ a.toNat := l
      have q := f.rest (a.toNat - g.out.toNat) (fun i => by have := n2 i; omega)
      rwa [show (world g).base .k3 + (a.toNat - g.out.toNat) = a.toNat by simp only [world]; omega] at q
end Zstd.Huff4
