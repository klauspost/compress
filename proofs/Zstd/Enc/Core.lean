import Zstd.Call
import Zstd.Enc.Entry
/-! `Pre` of `Enc/Contract.lean` as the regions of the proof's machine, a run of a loop there, and what that leaves as `Post`. -/
namespace Zstd.Enc
open Zstd.Asm
open Zstd.Huff (V)
open VG (Mem Addr Region InRegions)

/-- The regions of `Given`. -/
@[reducible] def reg (g : Given) : K → Region
  | .k0 => ⟨g.ctx, 120⟩ | .k1 => ⟨g.seqs, 16 * g.cnt⟩ | .k2 => ⟨g.out, g.cap⟩ | .k3 => ⟨g.tt .off, 2048⟩ | .k4 => ⟨g.tt .ml, 2048⟩ | .k5 => ⟨g.tt .ll, 2048⟩
  | .k6 => ⟨g.tb .off, 2 * g.en .off⟩ | .k7 => ⟨g.tb .ml, 2 * g.en .ml⟩ | .k8 => ⟨g.tb .ll, 2 * g.en .ll⟩ | _ => ⟨0, 0⟩
@[reducible] def world (g : Given) : World := .of (reg g) [.k0, .k2] fun _ => g.ctx.toNat
/-- One argument and no result, above the saved registers and the frame. -/
def lay (v : V) : Lay := ⟨1, 0, (frame v).1, (frame v).2, 0, none⟩

variable {g : Given} {P : Addr} {mem : Mem} {v : V}
theorem Pre.fixed (h : Pre g v P mem) (sp : (lay v).sp ≤ P.toNat) : Fixed (world g) (lay v) P.toNat (g.rd P) (g.wr v P) :=
  fixed_of (rk := [.k1, .k3, .k4, .k5, .k6, .k7, .k8]) h.places rfl (by cases v <;> rfl) (fun k => by cases k <;> simp) (by decide) (by cases v <;> decide) sp

theorem table_eq (p : Part) : table (world g) (fun _ => flat mem) p = g.table mem p := by
  cases p <;> simp only [table, Given.table, at32, at8, kt, kb, Nat.add_assoc, Table.mk.injEq, true_and, and_true, at16] <;>
  · refine funext fun c => congrArg BitVec.toInt (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, at16]; exact Nat.mod_eq_of_lt (le_lt2 ..)
theorem seq_eq (j : Nat) : seqAt (world g) (fun _ => flat mem) j = g.seq mem j := by
  simp only [seqAt, Given.seq, at32, at8, Nat.add_assoc]
theorem run_eq (n : Nat) (x) : run (world g) (fun _ => flat mem) n x = seqs (g.table mem) (g.seq mem) n x := by
  rw [run, show table (world g) (fun _ => flat mem) = g.table mem from funext table_eq, show seqAt (world g) (fun _ => flat mem) = g.seq mem from funext seq_eq]

/-- What a run leaves in the proof's machine. -/
def Done (g : Given) (mem : Mem) (u : St) : Prop :=
  ∃ k n, (n ≤ 7 ∨ g.cnt = 0) ∧ 8 * k + n ≤ g.n + 89 * g.cnt ∧ Fin (world g) (fun _ => flat mem) g.pos (seqs (g.table mem) (g.seq mem) g.cnt (g.start mem)) k n u
/-- **What the architectures' theorems come from.** -/
theorem Pre.run (h : Pre g v P mem) (sp : (lay v).sp ≤ P.toNat) :
    (∀ i, i < (lay v).args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code v) (world g) (Done g mem) (code v .entry) s := by
  have X := h.fixed sp
  have l1 : g.seqs.toNat + 16 * g.cnt < 281474976710656 := X.hi .k1
  have pr : ∀ {a : Addr} {b : BitVec 64}, mem.readW a 64 = b → le (flat mem) a.toNat 8 = b.toNat := fun e => by rw [← flat64, e]
  have pd : ∀ {d : Nat} {b : BitVec 64}, mem.readW (g.ctx + BitVec.ofNat 64 d) 64 = b → le (flat mem) (g.ctx.toNat + d) 8 = b.toNat := fun e => by rw [← at64, e]
  obtain ⟨n1, n2, n3⟩ := h.n
  obtain ⟨ok, o1, o2⟩ := h.good
  refine ⟨fun i hi => ?_, fun s hs => ?_⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [show BitVec.ofNat 64 (P.toNat + 8 * 0) = P by bv_omega, flat_read]; exact pr h.arg
  · refine entry (M := fun _ => flat mem) (cnt := g.cnt) (pos := g.pos) (cap := g.cap) (lim := g.n + 89 * g.cnt) (en := g.en) (ok := fun p s => ok p s ∧ s < 65536)
      (st := (g.start mem).2) (b := (g.start mem).1) (n0 := g.n)
      ⟨rfl, rfl, rfl, fun p => by cases p <;> rfl, fun p => by cases p <;> rfl, rfl, rfl, X.hi, h.room, fun p s j q hj => ?_⟩
      ⟨rfl, fun c => ?_, (at64 ..).symm.trans h.cnt, pd h.out, (at64 ..).symm.trans h.pos, (at64 ..).symm, (at64 ..).symm.trans n1, rfl, fun p => ?_, fun p => ?_, fun p => (at16 ..).symm⟩
      n2 n3 (fun _ p => ⟨o1 p, (mem.readW (g.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16).isLt⟩) (Nat.le_refl _) (fun k n u c l f => ⟨k, n, c, l, by rw [run_eq] at f; exact f⟩) (congrFun hs)
    · have := o2 p s j q.1 hj
      simp only [table_eq, seq_eq]
      exact ⟨q.2, this.1, this.2.1, this.2.2.1, ⟨this.2.2.2.1, (mem.readW _ 16).isLt⟩, this.2.2.2.2⟩
    · refine (pr (h.seqs c)).trans ?_
      show (g.seqs + BitVec.ofNat 64 (16 * (g.cnt - 1))).toNat = g.seqs.toNat + 16 * (g.cnt - 1); bv_omega
    · refine (pd (h.tt p)).trans ?_; cases p <;> rfl
    · refine (pd (h.tb p)).trans ?_; cases p <;> rfl

theorem Pre.post (h : Pre g v P mem) (sp : (lay v).sp ≤ P.toNat) {mem' : Mem} {u : St} (f : Done g mem u)
    {sl : Nat → Nat} (r : MRel (world g) (lay v) P.toNat mem mem' u.mem u.rt sl) : Post g v P mem mem' := by
  obtain ⟨k, n, c, l, f⟩ := f
  have X := h.fixed sp
  have l0 : g.ctx.toNat + 120 < 281474976710656 := X.hi .k0
  have l2 : g.out.toNat + g.cap < 281474976710656 := X.hi .k2
  have w : ∀ (d : Nat), d + 8 ≤ 120 → (mem'.readW (g.ctx + BitVec.ofNat 64 d) 64).toNat = le u.m0 (g.ctx.toNat + d) 8 := fun d hd => by
    simp only [Mem.readW, BitVec.setWidth_eq]; exact r.at X .k0 rfl hd (by decide)
  have room : g.pos + k + 8 ≤ g.cap := by have := h.room; omega
  have fl : ∀ a : Addr, flat mem a.toNat = mem a := fun a => by simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨k, n, ⟨f.len, c⟩, fun i hi => ?_, (w 48 (by decide)).trans f.c, (w 56 (by decide)).trans f.n, (w 40 (by decide)).trans f.pos, fun p => ?_, fun a ha => ?_, room⟩
  · have e : (g.out + BitVec.ofNat 64 (g.pos + i)).toNat = g.out.toNat + g.pos + i := by bv_omega
    rw [← r.bytes .k2 _ (by show g.out.toNat ≤ _; omega) (by show _ < g.out.toNat + g.cap; omega), e]; exact f.mem i hi
  · refine Eq.trans ?_ (f.s p)
    simp only [Mem.readW, BitVec.setWidth_eq]; exact r.at X .k0 rfl (by show _ ≤ 120; cases p <;> decide) (by decide)
  · have n1 := out_of ha (b := g.ctx + 40) (n := 24) (by simp) (by bv_omega)
    have n2 := out_of ha (b := g.ctx + 112) (n := 6) (by simp) (by bv_omega)
    have n3 := out_of ha (b := g.out + BitVec.ofNat 64 g.pos) (n := k + 8) (by simp) (by bv_omega)
    rw [show (g.ctx + 40).toNat = g.ctx.toNat + 40 by bv_omega] at n1
    rw [show (g.ctx + 112).toNat = g.ctx.toNat + 112 by bv_omega] at n2
    rw [show (g.out + BitVec.ofNat 64 g.pos).toNat = g.out.toNat + g.pos by bv_omega] at n3
    by_cases c0 : g.ctx.toNat ≤ a.toNat ∧ a.toNat < g.ctx.toNat + 120
    · rw [← r.bytes .k0 a c0.1 c0.2, ← fl a]; exact f.m0 _ (by show _ < g.ctx.toNat + 40 ∨ (g.ctx.toNat + 64 ≤ _ ∧ _ < g.ctx.toNat + 112) ∨ g.ctx.toNat + 118 ≤ _; omega)
    by_cases c2 : g.out.toNat ≤ a.toNat ∧ a.toNat < g.out.toNat + g.cap
    · rw [← r.bytes .k2 a c2.1 c2.2, ← fl a]; exact f.rest _ (by show _ < g.out.toNat + g.pos ∨ g.out.toNat + g.pos + k + 8 ≤ _; omega)
    refine r.same a (fun j w => ?_) (by simp only [lay]; omega) (not_frame X ha fun r h => by simp only [List.mem_cons]; exact .inr (.inr (.inr h)))
    cases j <;> first | exact c0 | exact c2 | exact absurd w Bool.false_ne_true
end Zstd.Enc
