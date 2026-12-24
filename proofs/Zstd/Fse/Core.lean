import Zstd.Call
import Zstd.Fse.Build
import Zstd.Fse.Contract
/-! `Pre` of `Fse/Contract.lean` as the regions of the proof's machine, a run of `buildDtable_asm` there, and what that leaves as `Post`. -/
namespace Zstd.Fse
open Zstd.Asm
open VG (Mem Addr Region InRegions)

/-- The first block. -/
theorem entry (a : Arch) {W : World} {L : Nat} {c : List Int} {M0 M1 M3 M5 : Nat → Asm.Byte} (G : Fx W L c M3) {Q : St → Prop}
    (a0 : W.arg 0 + 4096 = W.base .k1) (a1 : W.arg 1 = W.base .k0)
    (p2 : le M0 (W.base .k0) 8 = W.base .k2) (p3 : le M0 (W.base .k0 + 8) 8 = W.base .k3) (p4 : le M0 (W.base .k0 + 16) 8 = W.base .k4)
    (p5 : le M0 (W.base .k0 + 24) 8 = W.base .k5) (n : le M1 (W.base .k1) 2 = c.length) (l : le M1 (W.base .k1 + 2) 1 = L)
    (go : ∀ t, O3 W L c M5 t → Q t) (s : St) (m0 : s.m0 = M0) (m1 : s.m1 = M1) (m3 : s.m3 = M3) (m5 : s.m5 = M5) :
    Run (code a) W Q (code a .entry) s := by
  obtain ⟨T1, T2, T3⟩ := G.v.size
  have log := G.v.log
  have l0 := G.l0; have l1 := G.l1; have h0 := G.hi .k0; have h1 := G.hi .k1
  have next : ∀ t, I1 W L c M3 M5 0 t → Run (code a) W Q (code a .init_main_loop_condition) t := fun t h =>
    init_loop a G (fun t h => spread_loop a G (fun t h => build_loop a G go _ 0 t rfl
      ⟨h.toCom, h.r8, by omega, fun k hk => by rw [h.tab k hk]; simp [num], fun j _ => h.sym j, fun j hj => absurd hj (Nat.not_lt_zero j)⟩) _ 0 0 t rfl (h.start G)) _ 0 t rfl h
  have e2 : W.arg 0 + 4096 = W.base .k1 := a0
  have e3 : W.arg 0 + 4098 = W.base .k1 + 2 := by omega
  have eL : L % 64 = L := by omega
  have eT : 2 ^ L % W64 = 2 ^ L := by omega
  cases a <;>
  · uc
    repeat (x1; try simp only [m0, m1, a1, e2, e3, p2, p3, p4, p5, n, l, eL, eT, Nat.zero_or, Nat.one_mul])
    refine .jmp (next _ ⟨⟨rfl, rfl, rfl, rfl, rfl, m3, m5⟩, rfl, rfl, Nat.zero_le _, rfl, ?_, fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    simp only [lowsTo, List.range_zero, List.filter_nil, List.length_nil]; omega

/-- The regions of `Given`. -/
@[reducible] def reg (g : Given) : K → Region
  | .k0 => ⟨g.ctx, 32⟩ | .k1 => ⟨g.s + 4096, 3⟩ | .k2 => ⟨g.stateTable, 2 * g.c.length⟩ | .k3 => ⟨g.norm, 2 * g.c.length⟩ | .k4 => ⟨g.dt, 8 * 2 ^ g.L⟩
  | .k5 => ⟨g.ext, 8 * g.c.length⟩ | _ => ⟨0, 0⟩
@[reducible] def world (g : Given) : World := .of (reg g) [.k2, .k4] fun i => match i with | 0 => g.s.toNat | _ => g.ctx.toNat
/-- Two arguments, 8 bytes above the stack pointer, and a result: a function of Go's that has no frame, on both architectures. -/
def lay : Lay := ⟨2, 8, 8, 0, 0, none⟩

variable {g : Given} {P : Addr} {mem : Mem}
theorem Pre.fixed (h : Pre g P mem) (sp : 8 ≤ P.toNat) : Fixed (world g) lay P.toNat (g.rd P) (g.wr P) :=
  fixed_of (rk := [.k0, .k1, .k3, .k5]) h.places rfl rfl (fun k => by cases k <;> simp) (by decide) (by decide) sp

/-- **What both architectures' theorems come from.** -/
theorem Pre.run (h : Pre g P mem) (sp : 8 ≤ P.toNat) (a : Arch) : (∀ i, i < lay.args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code a) (world g) (O3 (world g) g.L g.c (flat mem)) (code a .entry) s := by
  have X := h.fixed sp
  have pr : ∀ {a : Addr} {b : BitVec 64}, mem.readW a 64 = b → le (flat mem) a.toNat 8 = b.toNat := fun e => by rw [← flat64, e]
  have lc : g.ctx.toNat + 32 < 281474976710656 := X.hi .k0
  have ln : g.norm.toNat + 2 * g.c.length < 281474976710656 := X.hi .k3
  have ls : (g.s + 4096).toNat + 3 < 281474976710656 := X.hi .k1
  have lp : P.toNat + 24 < 281474976710656 := X.top
  have l0 := h.low
  obtain ⟨q0, q1⟩ := h.args; obtain ⟨p2, p3, p4, p5⟩ := h.ptrs
  have p2 := pr p2; have p3 := pr p3; have p4 := pr p4; have p5 := pr p5
  rw [show (g.ctx + 8).toNat = g.ctx.toNat + 8 by bv_omega] at p3
  rw [show (g.ctx + 16).toNat = g.ctx.toNat + 16 by bv_omega] at p4
  rw [show (g.ctx + 24).toNat = g.ctx.toNat + 24 by bv_omega] at p5
  have n := h.symbolLen; have l := h.log
  rw [flat16] at n; rw [flat8, show (g.s + 4098).toNat = (g.s + 4096).toNat + 2 by bv_omega] at l
  refine ⟨fun i hi => ?_, fun s hs => ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp only [lay] at hi; omega
    · rw [show BitVec.ofNat 64 (P.toNat + 8 * 0) = P by bv_omega, flat_read]; exact pr q0
    · rw [show BitVec.ofNat 64 (P.toNat + 8 * 1) = P + 8 by bv_omega, flat_read]; exact pr q1
  · refine entry a ⟨h.valid, h.few, rfl, rfl, rfl, rfl, rfl, rfl, X.hi, rfl, rfl, fun k hk => ?_⟩ ?_ rfl p2 p3 p4 p5 n l (fun t h => h) s
      (congrFun hs .k0) (congrFun hs .k1) (congrFun hs .k3) (congrFun hs .k5)
    · have e := h.norm k hk
      have f := flat16 mem (g.norm + BitVec.ofNat 64 (2 * k))
      rw [show (g.norm + BitVec.ofNat 64 (2 * k)).toNat = g.norm.toNat + 2 * k by bv_omega] at f
      refine f.symm.trans ?_
      rw [← e, BitVec.toInt_eq_toNat_cond]; have := (mem.readW (g.norm + BitVec.ofNat 64 (2 * k)) 16).isLt; split <;> omega
    · show g.s.toNat + 4096 = (g.s + 4096).toNat; bv_omega
theorem Pre.post (h : Pre g P mem) (sp : 8 ≤ P.toNat) {mem' : Mem} {u : St} (o : O3 (world g) g.L g.c (flat mem) u) {sl : Nat → Nat} (r : MRel (world g) lay P.toNat mem mem' u.mem u.rt sl) :
    Post g P mem mem' := by
  have X := h.fixed sp
  have lp : P.toNat + 24 < 281474976710656 := X.top
  have ld : g.dt.toNat + 8 * 2 ^ g.L < 281474976710656 := X.hi .k4
  have le' : g.ext.toNat + 8 * g.c.length < 281474976710656 := X.hi .k5
  have lt : g.stateTable.toNat + 2 * g.c.length < 281474976710656 := X.hi .k2
  have eP : BitVec.ofNat 64 (P.toNat + 8 * lay.args) = P + 16 := by simp only [lay]; bv_omega
  refine ⟨?_, fun j hj => ?_, fun a ha => ?_⟩
  · have := r.rt; rw [o.rt, eP] at this
    refine BitVec.eq_of_toNat_eq ?_; simp only [Mem.readW, BitVec.setWidth_eq]; exact this
  · obtain ⟨k1, k2⟩ := h.valid.symbol_ok hj
    have a := o.all j hj
    have e : (mem'.readW (g.dt + BitVec.ofNat 64 (8 * j)) 64).toNat = le u.m4 (g.dt.toNat + 8 * j) 8 := by
      simp only [Mem.readW, BitVec.setWidth_eq]
      refine read_le _ _ _ _ _ fun i hi => ?_
      have q : (g.dt + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = g.dt.toNat + 8 * j + i := by bv_omega
      rw [← q]; exact r.bytes .k4 _ (by rw [q]; simp only [world]; omega) (by rw [q]; simp only [world]; omega)
    have e2 := flat64 mem (g.ext + BitVec.ofNat 64 (8 * (cell g.L g.c j).sym))
    have k1 : (cell g.L g.c j).sym < g.c.length := k1
    rw [show (g.ext + BitVec.ofNat 64 (8 * (cell g.L g.c j).sym)).toNat = g.ext.toNat + 8 * (cell g.L g.c j).sym by bv_omega] at e2
    have a : le u.m4 (g.dt.toNat + 8 * j) 8 = word (le (flat mem) (g.ext.toNat + 8 * (cell g.L g.c j).sym) 8) (cell g.L g.c j) := a
    have b : (cell g.L g.c j).bits ≤ 9 ∧ (cell g.L g.c j).base < 512 := by
      have := h.valid.size; have := h.valid.log; have := h.valid.le k1; have := num_le (L := g.L) (c := g.c) j (cell g.L g.c j).sym
      have k2 : cells (g.c.getD (cell g.L g.c j).sym 0) ≤ num g.L g.c j (cell g.L g.c j).sym := Nat.le_add_right ..
      have k3 : 1 ≤ cells (g.c.getD (cell g.L g.c j).sym 0) := by assumption
      have := lead (L := g.L) (x := num g.L g.c j (cell g.L g.c j).sym) (by omega) (by omega)
      rw [cell_num] at *; dsimp only at *; omega
    refine BitVec.eq_of_toNat_eq ?_
    rw [e, a, Given.word, word, BitVec.toNat_or, BitVec.toNat_or, e2, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      show (cell g.L g.c j).bits % 2 ^ 64 = (cell g.L g.c j).bits by omega,
      show (cell g.L g.c j).base % 2 ^ 64 * 2 ^ 16 % 2 ^ 64 = (cell g.L g.c j).base * 65536 by omega]
  · have n : ∀ {b : Addr} {n : Nat}, ⟨b, n⟩ ∈ g.wr P → b.toNat + n < 281474976710656 → ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) :=
      fun m l c => ha ⟨_, m, by simp only [Region.Contains]; bv_omega⟩
    refine r.same a (fun k w => ?_) ?_ (by simp only [lay]; omega)
    · cases k <;> first | exact absurd w Bool.false_ne_true | skip
      all_goals simp only [world]; first | exact n (by simp [Given.wr]) lt | exact n (by simp [Given.wr]) ld
    · have := n (b := P + 16) (n := 8) (by simp [Given.wr]) (by bv_omega)
      rwa [show (P + 16).toNat = P.toNat + 8 * lay.args by simp only [lay]; bv_omega] at this
end Zstd.Fse
