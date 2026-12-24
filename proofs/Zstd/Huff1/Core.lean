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

/-- **What the architectures' theorems come from.** -/
theorem Pre.run (h : Pre g z P mem) (sp : 8 ≤ P.toNat) (v : V) : (∀ i, i < lay.args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code v z) (world g)
      (fun u => ∃ k o c, Fin (world g) g.T z (g.N mem) g.n g.cap g.p (flat mem) (flat mem) (flat mem) k o c u) (code v z .entry) s := by
  have X := h.fixed sp
  have lc : g.src.toNat + g.n < 281474976710656 := X.hi .k4
  obtain ⟨p1, p3, p2, p5, p6, p4⟩ := h.ptrs
  obtain ⟨ol, cl⟩ := h.place
  refine ⟨arg_ok h.arg, fun s hs => ?_⟩
  exact entry v (M2 := flat mem) (M4 := flat mem)
    ⟨h.valid, h.log, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, X.hi, fun x hx => (at16 ..).symm.trans (h.table x hx), flat_read ..⟩ rfl (read_of p1) (read_at p3) (read_at p2) (read_at p5)
    ((read_at p6).trans (by show _ = g.src.toNat + g.o; bv_omega)) (read_of p4) ((at8 mem g.ctx 8).symm.trans h.peekBits) ((at64 mem g.ctx 24).symm.trans h.outCap)
    ((read_at h.value).trans (cont_at ol)) ((at8 mem g.br 40).symm.trans h.bitsRead) ol cl
    (fun k o c u f => ⟨k, o, c, f⟩) s (congrFun hs .k0) (congrFun hs .k1) (congrFun hs .k2) (congrFun hs .k3) (congrFun hs .k4)

theorem Pre.post (h : Pre g z P mem) (sp : 8 ≤ P.toNat) {mem' : Mem} {u : St} (f : ∃ k o c, Fin (world g) g.T z (g.N mem) g.n g.cap g.p (flat mem) (flat mem) (flat mem) k o c u)
    {sl : Nat → Nat} (r : MRel (world g) lay P.toNat mem mem' u.mem u.rt sl) : Post g z mem mem' := by
  obtain ⟨k, o, c, f⟩ := f
  refine ⟨k, o, c, ?_⟩
  have X := h.fixed sp
  have lc : g.ctx.toNat + 64 < 281474976710656 := X.hi .k0
  have lb : g.br.toNat + 48 < 281474976710656 := X.hi .k1
  have lo : g.out.toNat + g.cap < 281474976710656 := X.hi .k3
  have m0 : u.m0 = put (flat mem) (g.ctx.toNat + 40) 8 (byteOf k) := f.m0
  obtain ⟨b, hb, m1⟩ := f.m1
  have m1 : u.m1 = put (put (put (flat mem) (g.br.toNat + 24) 8 (byteOf o)) (g.br.toNat + 32) 8 (byteOf (cont (g.N mem) o c))) (g.br.toNat + 40) 1 (byteOf b) := m1
  have room := f.room; have ol := f.ol; have ls : g.src.toNat + g.n < 281474976710656 := X.hi .k4
  refine ⟨⟨room, fun i hi => (r.byte X .k3 rfl (Nat.lt_of_lt_of_le hi room)).trans (f.out i hi)⟩, ?_, ⟨f.at', ol, f.cl⟩, ?_, BitVec.eq_of_toNat_eq ?_, ?_, f.stop, fun a ha => ?_⟩
  · refine (r.num X .k0 (a := g.ctx) rfl (d := 40) (Nat.le_of_ble_eq_true rfl)).trans ?_
    show le u.m0 _ _ = _; rw [m0]; exact le_put (by omega)
  · refine (r.num X .k1 (a := g.br) rfl (d := 24) (Nat.le_of_ble_eq_true rfl)).trans ?_
    show le u.m1 (g.br.toNat + 24) 8 = _; rw [m1, le_put_ne (by omega), le_put_ne (by omega)]; exact le_put (by omega)
  · refine (r.num X .k1 (a := g.br) rfl (d := 32) (Nat.le_of_ble_eq_true rfl)).trans (Eq.trans ?_ (cont_at ol).symm)
    show le u.m1 (g.br.toNat + 32) 8 = _; rw [m1, le_put_ne (by omega)]; exact le_put (cont_lt ..)
  · refine (congrArg BitVec.toNat (r.byte X .k1 (a := g.br) rfl (d := 40) (Nat.le_of_ble_eq_true rfl))).trans ?_
    show (u.m1 (g.br.toNat + 40)).toNat = _; rw [← le_one, m1]; exact le_put_mod.trans hb
  · have n1 := out_of ha (b := g.out) (n := k) (by simp) (by omega)
    have n2 := out_at ha (b := g.ctx) (d := 40) (n := 8) (by simp) (by omega)
    have n3 := out_at ha (b := g.br) (d := 24) (n := 17) (by simp) (by omega)
    refine r.kept (fun j w l _ => ?_) (by simp only [lay]; omega) (by simp only [lay]; omega)
    cases j <;> first | exact absurd w Bool.false_ne_true | skip
    · show u.m0 _ = _; rw [m0]; simp only [put]; rw [ite_eq_right (by omega)]
    · show u.m1 _ = _; rw [m1]; simp only [put]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · have l : g.out.toNat ≤ a.toNat := l
      have q := f.rest (a.toNat - g.out.toNat) (by omega)
      rwa [show (world g).base .k3 + (a.toNat - g.out.toNat) = a.toNat by simp only [world]; omega] at q
end Zstd.Huff1
