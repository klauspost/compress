import Zstd.Call
import Zstd.Huff1.Loop
import Zstd.Huff1.Contract
/-! `Pre` of `Huff1/Contract.lean` as the regions of the proof's machine, a run of a loop there, and what that leaves as `Post`. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Huff1
open Zstd.Asm Zstd.Huff
open VG (Mem Addr Region InRegions)

/-- The first block. -/
theorem entry (v : V) {W : World} {T : Table} {z : Z} {N n cap o c : Nat} {M0 M1 M2 M3 M4 : Nat → Asm.Byte} (G : Fx W T z N n cap M2 M4) {Q : St → Prop}
    (a0 : W.arg 0 = W.base .k0) (p1 : le M0 (W.base .k0) 8 = W.base .k1) (p3 : le M0 (W.base .k0 + 16) 8 = W.base .k3)
    (p2 : le M0 (W.base .k0 + 32) 8 = W.base .k2) (p5 : le M0 (W.base .k0 + 48) 8 = W.base .k4) (p6 : le M0 (W.base .k0 + 56) 8 = W.base .k4 + o)
    (p4 : le M1 (W.base .k1) 8 = W.base .k4) (pk : le M0 (W.base .k0 + 8) 1 = 64 - T.L) (pc : le M0 (W.base .k0 + 24) 8 = cap)
    (b1 : le M1 (W.base .k1 + 32) 8 = cont N o c) (b2 : le M1 (W.base .k1 + 40) 1 = c) (ol : o + 8 ≤ n) (cl : c ≤ 7)
    (go : ∀ k o' c' u, Fin W T z N n cap (8 * o + 64 - c) M0 M1 M3 k o' c' u → Q u)
    (s : St) (m0 : s.m0 = M0) (m1 : s.m1 = M1) (m2 : s.m2 = M2) (m3 : s.m3 = M3) (m4 : s.m4 = M4) :
    Run (code v z) W Q (code v z .entry) s := by
  have u0 := G.hi .k0; have u1 := G.hi .k1; have u3 := G.hi .k3
  have l0 := G.l0; have l1 := G.l1; have l3 := G.l3
  have next := fun t h => outer_loop v G (M0 := M0) (M1 := M1) (M3 := M3) (p := 8 * o + 64 - c) (Q := Q) p1 p3 p4 go cap 0 o c t rfl (Nat.zero_le _) cl h
  cases v <;> cases z <;>
  · uc
    repeat (x1; try simp only [m0, m1, a0, p1, p2, p3, p4, p5, p6, pk, pc, b1, b2])
    refine .jmp (next _ ⟨rfl, rfl, rfl, ?_, rfl, by first | rfl | assumption, by first | rfl | assumption, m2, m4, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ol, fun i hi => ?_, fun i _ => ?_⟩)
    · dsimp only [vw]; omega
    · dsimp only [vw]; omega
    · dsimp only [vw]; omega
    · omega
    · exact absurd hi (Nat.not_lt_zero i)
    · dsimp only; rw [m3]

/-- The regions of `Given`. -/
@[reducible] def reg (g : Given) : K → Region
  | .k0 => ⟨g.ctx, 64⟩ | .k1 => ⟨g.br, 48⟩ | .k2 => ⟨g.tbl, 2 * 2 ^ g.T.L⟩ | .k3 => ⟨g.out, g.cap⟩ | .k4 => ⟨g.src, g.n⟩ | _ => ⟨0, 0⟩
@[reducible] def world (g : Given) : World := .of (reg g) [.k0, .k1, .k3] fun _ => g.ctx.toNat
/-- One argument, 8 bytes above the stack pointer, and no result. -/
def lay : Lay := ⟨1, 0, 8, 0, 0, none⟩

variable {g : Given} {P : Addr} {mem : Mem} {z : Z}
theorem Pre.fixed (h : Pre g z P mem) (sp : 8 ≤ P.toNat) : Fixed (world g) lay P.toNat (g.rd P) g.wr :=
  fixed_of (rk := [.k2, .k4]) h.places rfl rfl (fun k => by cases k <;> simp) (by decide) (by decide) sp

theorem win_word (X : g.src.toNat + g.n < 281474976710656) {o c : Nat} (ho : o + 8 ≤ g.n) :
    (mem.readW (g.src + BitVec.ofNat 64 o) 64 <<< c).toNat = cont (g.N mem) o c := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, flat64, show (g.src + BitVec.ofNat 64 o).toNat = g.src.toNat + o by bv_omega, le_win ho, cont, Given.N, flat_read]

/-- **What the architectures' theorems come from.** -/
theorem Pre.run (h : Pre g z P mem) (sp : 8 ≤ P.toNat) (v : V) : (∀ i, i < lay.args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code v z) (world g)
      (fun u => ∃ k o c, Fin (world g) g.T z (g.N mem) g.n g.cap g.p (flat mem) (flat mem) (flat mem) k o c u) (code v z .entry) s := by
  have X := h.fixed sp
  have pr : ∀ {a : Addr} {b : BitVec 64}, mem.readW a 64 = b → le (flat mem) a.toNat 8 = b.toNat := fun e => by rw [← flat64, e]
  have lc : g.ctx.toNat + 64 < 281474976710656 := X.hi .k0
  have lb : g.br.toNat + 48 < 281474976710656 := X.hi .k1
  have lt : g.tbl.toNat + 2 * 2 ^ g.T.L < 281474976710656 := X.hi .k2
  have ls : g.src.toNat + g.n < 281474976710656 := X.hi .k4
  obtain ⟨p1, p3, p2, p5, p6, p4⟩ := h.ptrs
  obtain ⟨ol, cl⟩ := h.place
  have p1 := pr p1; have p2 := pr p2; have p3 := pr p3; have p4 := pr p4; have p5 := pr p5; have p6 := pr p6
  have k1 := h.peekBits; have k2 := h.outCap; have k3 := h.bitsRead; have k4 := congrArg BitVec.toNat h.value
  rw [show (g.ctx + 16).toNat = g.ctx.toNat + 16 by bv_omega] at p3
  rw [show (g.ctx + 32).toNat = g.ctx.toNat + 32 by bv_omega] at p2
  rw [show (g.ctx + 48).toNat = g.ctx.toNat + 48 by bv_omega] at p5
  rw [show (g.ctx + 56).toNat = g.ctx.toNat + 56 by bv_omega, show (g.src + BitVec.ofNat 64 g.o).toNat = g.src.toNat + g.o by bv_omega] at p6
  rw [flat8, show (g.ctx + 8).toNat = g.ctx.toNat + 8 by bv_omega] at k1
  rw [flat64, show (g.ctx + 24).toNat = g.ctx.toNat + 24 by bv_omega] at k2
  rw [flat8, show (g.br + 40).toNat = g.br.toNat + 40 by bv_omega] at k3
  rw [win_word ls ol, flat64, show (g.br + 32).toNat = g.br.toNat + 32 by bv_omega] at k4
  refine ⟨fun i hi => ?_, fun s hs => ?_⟩
  · obtain rfl : i = 0 := by simp only [lay] at hi; omega
    rw [show BitVec.ofNat 64 (P.toNat + 8 * 0) = P by bv_omega, flat_read]; exact pr h.arg
  · refine entry v (M2 := flat mem) (M4 := flat mem) ⟨h.valid, h.log, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, X.hi, fun x hx => ?_, flat_read ..⟩ rfl p1 p3 p2 p5 p6 p4 k1 k2 k4 k3 ol cl
      (fun k o c u f => ⟨k, o, c, f⟩) s (congrFun hs .k0) (congrFun hs .k1) (congrFun hs .k2) (congrFun hs .k3) (congrFun hs .k4)
    have e := h.table x hx
    rw [flat16, show (g.tbl + BitVec.ofNat 64 (2 * x)).toNat = g.tbl.toNat + 2 * x by bv_omega] at e; exact e

theorem Pre.post (h : Pre g z P mem) (sp : 8 ≤ P.toNat) {mem' : Mem} {u : St} (f : ∃ k o c, Fin (world g) g.T z (g.N mem) g.n g.cap g.p (flat mem) (flat mem) (flat mem) k o c u)
    {sl : Nat → Nat} (r : MRel (world g) lay P.toNat mem mem' u.mem u.rt sl) : Post g z mem mem' := by
  obtain ⟨k, o, c, f⟩ := f
  refine ⟨k, o, c, ?_⟩
  have X := h.fixed sp
  have lc : g.ctx.toNat + 64 < 281474976710656 := X.hi .k0
  have lb : g.br.toNat + 48 < 281474976710656 := X.hi .k1
  have lo : g.out.toNat + g.cap < 281474976710656 := X.hi .k3
  have ls : g.src.toNat + g.n < 281474976710656 := X.hi .k4
  have m0 : u.m0 = put (flat mem) (g.ctx.toNat + 40) 8 (byteOf k) := f.m0
  obtain ⟨b, hb, m1⟩ := f.m1
  have m1 : u.m1 = put (put (put (flat mem) (g.br.toNat + 24) 8 (byteOf o)) (g.br.toNat + 32) 8 (byteOf (cont (g.N mem) o c))) (g.br.toNat + 40) 1 (byteOf b) := m1
  have room := f.room; have ol := f.ol
  have w : ∀ {j a n w}, (a : Addr).toNat = n → Rd (world g) j n w → 0 < w → (mem'.read a w).toNat = le (u.mem j) n w := fun e o p => (r.ld X e o p).2
  have at0 : ∀ {a : Addr}, g.ctx.toNat ≤ a.toNat → a.toNat < g.ctx.toNat + 64 → u.m0 a.toNat = mem' a := fun {a} => r.bytes .k0 a
  have at1 : ∀ {a : Addr}, g.br.toNat ≤ a.toNat → a.toNat < g.br.toNat + 48 → u.m1 a.toNat = mem' a := fun {a} => r.bytes .k1 a
  have at3 : ∀ {a : Addr}, g.out.toNat ≤ a.toNat → a.toNat < g.out.toNat + g.cap → u.m3 a.toNat = mem' a := fun {a} => r.bytes .k3 a
  have fl : ∀ a : Addr, flat mem a.toNat = mem a := fun a => by simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨room, fun i hi => ?_⟩, ?_, ⟨f.at', ol, f.cl⟩, ?_, ?_, ?_, f.stop, fun a ha => ?_⟩
  · have e : (g.out + BitVec.ofNat 64 i).toNat = g.out.toNat + i := by bv_omega
    rw [← at3 (by omega) (by omega), e]; exact f.out i hi
  · simp only [Mem.readW, BitVec.setWidth_eq]
    refine (w (j := .k0) (n := g.ctx.toNat + 40) (by bv_omega) (by simp only [Rd, world]; omega) (by decide)).trans ?_
    show le u.m0 _ _ = _; rw [m0]; exact le_put (by omega)
  · simp only [Mem.readW, BitVec.setWidth_eq]
    refine (w (j := .k1) (n := g.br.toNat + 24) (by bv_omega) (by simp only [Rd, world]; omega) (by decide)).trans ?_
    show le u.m1 _ _ = _; rw [m1, le_put_ne (by omega), le_put_ne (by omega)]; exact le_put (by omega)
  · refine BitVec.eq_of_toNat_eq ?_
    rw [win_word ls ol]
    simp only [Mem.readW, BitVec.setWidth_eq]
    refine (w (j := .k1) (n := g.br.toNat + 32) (by bv_omega) (by simp only [Rd, world]; omega) (by decide)).trans ?_
    show le u.m1 _ _ = _; rw [m1, le_put_ne (by omega)]; exact le_put (cont_lt ..)
  · have e : (g.br + 40).toNat = g.br.toNat + 40 := by bv_omega
    rw [← at1 (by omega) (by omega), e, ← le_one, m1]; exact le_put_mod.trans hb
  · have n : ∀ {b : Addr} {n : Nat}, ⟨b, n⟩ ∈ [(⟨g.out, k⟩ : Region), ⟨g.ctx + 40, 8⟩, ⟨g.br + 24, 17⟩] → b.toNat + n < 281474976710656 → ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) :=
      fun m l c => ha ⟨_, m, by simp only [Region.Contains]; bv_omega⟩
    have n1 := n (b := g.out) (n := k) (by simp) (by omega)
    have n2 := n (b := g.ctx + 40) (n := 8) (by simp) (by bv_omega)
    have n3 := n (b := g.br + 24) (n := 17) (by simp) (by bv_omega)
    rw [show (g.ctx + 40).toNat = g.ctx.toNat + 40 by bv_omega] at n2
    rw [show (g.br + 24).toNat = g.br.toNat + 24 by bv_omega] at n3
    by_cases c0 : g.ctx.toNat ≤ a.toNat ∧ a.toNat < g.ctx.toNat + 64
    · rw [← at0 c0.1 c0.2, m0, ← fl a]; simp only [put]; rw [ite_eq_right (by omega)]
    by_cases c1 : g.br.toNat ≤ a.toNat ∧ a.toNat < g.br.toNat + 48
    · rw [← at1 c1.1 c1.2, m1, ← fl a]; simp only [put]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases c3 : g.out.toNat ≤ a.toNat ∧ a.toNat < g.out.toNat + g.cap
    · have q := f.rest (a.toNat - g.out.toNat) (by omega)
      rw [show (world g).base .k3 + (a.toNat - g.out.toNat) = a.toNat by simp only [world]; omega] at q
      rw [← at3 c3.1 c3.2, q, fl]
    refine r.same a (fun j w => ?_) (by simp only [lay]; omega) (by simp only [lay]; omega)
    cases j <;> first | exact absurd w Bool.false_ne_true | exact c0 | exact c1 | exact c3
end Zstd.Huff1
