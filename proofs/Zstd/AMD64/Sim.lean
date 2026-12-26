import Zstd.AMD64.Vg
import Zstd.Huff.Fn
/-! Each step of the proof's machine is one of Verified Garbage's x86-64 machine, so that a run of the one is a run of the other:
`run_vg`, at the end. -/
set_option linter.unusedSimpArgs false
namespace Zstd.AMD64
open Zstd.Asm
open VG hiding Byte
open VG.X86_64 hiding Src Cond

/-- Slot `i`. -/
def slotR : Nat → R
  | 0 => .f0 | 1 => .f1 | 2 => .f2 | 3 => .f3 | 4 => .f4 | 5 => .f5
  | 6 => .f6 | 7 => .f7 | 8 => .f8 | 9 => .f9 | 10 => .f10 | _ => .f11
theorem slot_eq {r : R} {i : Nat} (h : slot r = some i) : r = slotR i ∧ i < 12 := by cases r <;> cases h <;> exact ⟨rfl, by decide⟩
theorem slotR_reg (i : Nat) {d : R} {q : Reg} (h : reg d = some q) : ¬ slotR i = d := by
  rintro rfl; revert h; unfold slotR; split <;> intro h <;> cases h
theorem slotR_inj {i j : Nat} (hi : i < 12) (hj : j < 12) (h : slotR i = slotR j) : i = j := by
  have : ∀ i, i < 12 → ∀ j, j < 12 → slotR i = slotR j → i = j := by decide
  exact this i hi j hj h

/-- `s` describes the machine `v`, which began as `v0`. Go's arguments are at `P`. -/
structure Rel (W : World) (L : Lay) (P : Nat) (v0 v : State) (s : St) : Prop where
  g : ∀ {r q}, reg r = some q → (v.gpr q).toNat = s.get r
  mr : MRel W L P v0.mem v.mem s.mem s.rt fun i => s.get (slotR i)
  zf : ∀ b, s.zf = some b → v.zf = some b
  cf : ∀ b, s.cf = some b → v.cf = some b
  lf : ∀ b, s.lf = some b → ∃ g o, v.sf = some g ∧ v.of = some o ∧ (g != o) = b
  sf : ∀ b, s.sf = some b → v.sf = some b
  x : ∀ {r q}, vreg r = some q → (v.xmm q).toNat = s.get r
  gl : ∀ x, L.glob = some x → (v.syms x).toNat = W.base .k9
  sp : (v.gpr .rsp).toNat + L.sp = P
  k : v.rd = v0.rd ∧ v.wr = v0.wr ∧ v.gpr .rsp = v0.gpr .rsp

variable {W : World} {L : Lay} {P : Nat} {v0 v : State} {s : St}

theorem reg_inj {a b : R} {p q : Reg} (h : reg a = some p) (h' : reg b = some q) : p = q ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by subst e; exact Option.some.inj (h.symm.trans h')⟩
  subst e; cases a <;> cases h <;> cases b <;> first | rfl | cases h'
theorem reg_sp {a : R} {q : Reg} (h : reg a = some q) : ¬ Reg.rsp = q := by intro e; subst e; cases a <;> cases h

theorem vreg_inj {a b : R} {p q : XReg} (h : vreg a = some p) (h' : vreg b = some q) : p = q ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by subst e; exact Option.some.inj (h.symm.trans h')⟩
  subst e; cases a <;> cases h <;> cases b <;> first | rfl | cases h'
theorem reg_vreg {a b : R} {p : Reg} {q : XReg} (h : reg a = some p) (h' : vreg b = some q) : ¬ b = a := by
  rintro rfl; cases b <;> cases h <;> cases h'
theorem slotR_vreg (i : Nat) {d : R} {q : XReg} (h : vreg d = some q) : ¬ slotR i = d := by
  rintro rfl; revert h; unfold slotR; split <;> intro h <;> cases h

theorem Rel.set (h : Rel W L P v0 v s) {d : R} {q : Reg} (hd : reg d = some q) {w : BitVec 64} {n : Nat} (e : w.toNat = n) :
    Rel W L P v0 (v.setReg q w) (s.set d n) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := set_same s d n
  refine ⟨fun {r p} hr => ?_, by rw [c1, c2]; simp only [get_set, slotR_reg _ hd, ite_false]; exact h.mr, c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf,
    fun hr => by rw [get_set, ite_eq_right (reg_vreg hd hr)]; exact h.x hr, h.gl, ?_, ?_⟩
  · rw [get_set]; simp only [State.setReg, reg_inj hr hd]; split
    · exact e
    · exact h.g hr
  · simp only [State.setReg, reg_sp hd, ite_false]; exact h.sp
  · simp only [State.setReg, reg_sp hd, ite_false]; exact h.k
/-- A result in a vector register. -/
theorem Rel.setv (h : Rel W L P v0 v s) {d : R} {q : XReg} (hd : vreg d = some q) {w : BitVec 128} {n : Nat} (e : w.toNat = n) :
    Rel W L P v0 (v.setXmm q w) (s.set d n) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := set_same s d n
  refine ⟨fun hr => by rw [get_set, ite_eq_right (fun e => reg_vreg hr hd e.symm)]; exact h.g hr,
    by rw [c1, c2]; simp only [get_set, slotR_vreg _ hd, ite_false]; exact h.mr, c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf, fun {r p} hr => ?_, h.gl, h.sp, h.k⟩
  rw [get_set]; simp only [State.setXmm, vreg_inj hr hd]; split
  · exact e
  · exact h.x hr
theorem Rel.fls (h : Rel W L P v0 v s) {z c l n z' c' o g : Option Bool} (hz : ∀ b, z = some b → z' = some b)
    (hc : ∀ b, c = some b → c' = some b) (hl : ∀ b, l = some b → ∃ g1 o1, g = some g1 ∧ o = some o1 ∧ (g1 != o1) = b) (hs : ∀ b, n = some b → g = some b) :
    Rel W L P v0 (v.setFlags c' o z' g) (s.fls z c l n) :=
  ⟨fun {r q} hr => (h.g hr).trans (by cases r <;> rfl), h.mr, hz, hc, hl, hs, fun {r q} hr => (h.x hr).trans (by cases r <;> rfl), h.gl, h.sp, h.k⟩
theorem no {p : Bool → Prop} : ∀ b, none = some b → p b := fun _ q => by cases q
theorem yes {a b : Bool} (h : a = b) : ∀ c, some a = some c → some b = some c := by subst h; exact fun _ h => h
theorem Rel.fl (h : Rel W L P v0 v s) {z c l z' c' o g : Option Bool} (hz : ∀ b, z = some b → z' = some b)
    (hc : ∀ b, c = some b → c' = some b) (hl : ∀ b, l = some b → ∃ g1 o1, g = some g1 ∧ o = some o1 ∧ (g1 != o1) = b) :
    Rel W L P v0 (v.setFlags c' o z' g) (s.fl z c l) := h.fls hz hc hl no
theorem Rel.nofl (h : Rel W L P v0 v s) {z' c' o g : Option Bool} : Rel W L P v0 (v.setFlags c' o z' g) (s.fl none none none) := h.fl no no no
theorem Rel.store (h : Rel W L P v0 v s) {mem : Mem} {k : K} {m : Nat → Asm.Byte}
    (mr : MRel W L P v0.mem mem (fun j => if j = k then m else s.mem j) s.rt fun i => s.get (slotR i)) : Rel W L P v0 { v with mem := mem } (s.setm k m) := by
  obtain ⟨c0, c2, c3, c4, c5, c6, c1⟩ := setm_same s k m
  exact ⟨fun {r q} hr => (h.g hr).trans (c0 r).symm, by rw [c1, c2]; simp only [c0]; exact mr, c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf,
    fun {r q} hr => (h.x hr).trans (c0 r).symm, h.gl, h.sp, h.k⟩
/-- A result in a slot. -/
theorem Rel.slot (h : Rel W L P v0 v s) (l : L.slots ≤ 12) {mem : Mem} {i n : Nat} (hi : i < 12)
    (r : MRel W L P v0.mem mem s.mem s.rt fun j => if j = i then n else s.get (slotR j)) : Rel W L P v0 { v with mem := mem } (s.set (slotR i) n) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := set_same s (slotR i) n
  refine ⟨fun {r q} hr => ?_, ?_, c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf, fun hr => ?_, h.gl, h.sp, h.k⟩
  · rw [get_set, ite_eq_right (fun e => slotR_reg i hr e.symm)]; exact h.g hr
  · rw [c1, c2]
    refine ⟨r.bytes, r.arg, r.rt, r.same, fun j hj => (r.frm j hj).trans ?_⟩
    by_cases e : j = i
    · subst e; rw [ite_eq_left rfl, get_set, ite_eq_left rfl]
    · rw [ite_eq_right e, get_set]; split
      · next e' => exact absurd (slotR_inj (by omega) hi e') e
      · rfl
  · rw [get_set, ite_eq_right (fun e => slotR_vreg i hr e.symm)]; exact h.x hr

theorem ea_eq (h : Rel W L P v0 v s) {a : Adr} {m : MemOp} (e : adr a = some m) : (v.ea m).toNat = s.ea a := by
  obtain ⟨k, b, x, d, n, c⟩ := a
  cases x with
  | none =>
    simp only [adr, bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨p, hp, rfl⟩ := e
    have hb := h.g hp
    simp only [State.ea, St.ea, St.idx, BitVec.toNat_add, BitVec.toNat_ofInt, hb]; cases c <;> simp only [Sc.mul] <;> omega
  | some x =>
    simp only [adr, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at e
    obtain ⟨_, ⟨q, hq, rfl⟩, p, hp, rfl⟩ := e
    have hb := h.g hp; have hx := h.g hq
    simp only [State.ea, St.ea, St.idx, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_mul, hb, hx, BitVec.toNat_ofNat]
    cases c <;> simp only [Sc.mul] <;> omega
theorem imm_eq {n : Nat} (hn : n < 2147483648) : ((BitVec.ofNat 32 n).signExtend 64).toNat = n := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat]
  rw [ite_eq_right (by simp; omega)]; omega
theorem sp_ea (h : Rel W L P v0 v s) {k : Nat} (h2 : P + k < 281474976710656) : (v.ea (spOp (L.sp + k))).toNat = P + k := by
  have := h.sp
  simp only [State.ea, spOp, BitVec.toNat_add, BitVec.toNat_ofInt] at *
  omega
theorem slot_ea (X : Fixed W L P rd wr) (h : Rel W L P v0 v s) {i : Nat} (hi : i < L.slots) : (v.ea (slotOp L i)).toNat = P - L.sp + L.low + 8 * i := by
  have := h.sp; have := X.lay; have := X.top
  simp only [State.ea, slotOp, spOp, BitVec.toNat_add, BitVec.toNat_ofInt] at *
  omega
/-- Where a place in the variable of Go's is. -/
theorem glob_ea (X : Fixed W L P rd wr) (h : Rel W L P v0 v s) {x : String} (hx : L.glob = some x) {o w : Nat} (r : Rd W .k9 (W.base .k9 + o) w) :
    (v.syms x + BitVec.ofNat 64 o).toNat = W.base .k9 + o := by
  have := h.gl x hx; have := X.hi .k9; have := r.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem src_eq (X : Fixed W L P v.rd v.wr) (h : Rel W L P v0 v s) {x : Src} {y} (e : src L x = some y) : ∃ w, readSrc v y = some w ∧ w.toNat = s.src x := by
  cases x with
  | r r =>
    simp only [src] at e; split at e
    · next i hi =>
      split at e
      · next c =>
        cases e
        obtain ⟨p, r'⟩ := h.mr.lds X c (slot_ea X h c)
        refine ⟨v.mem.readW (v.ea (slotOp L i)) 64, by simp only [readSrc, State.load64, p, ite_true], ?_⟩
        simp only [Mem.readW, BitVec.setWidth_eq]; exact r'.trans (by rw [← (slot_eq hi).1])
      · cases e
    · simp only [Option.map_eq_some_iff] at e; obtain ⟨q, hq, rfl⟩ := e; exact ⟨_, rfl, h.g hq⟩
  | i n =>
    simp only [src] at e; split at e
    · next hn => cases e; exact ⟨_, rfl, imm_eq hn⟩
    · cases e
theorem beq_zero {n : Nat} (r : BitVec n) : (r == 0) = decide (r.toNat = 0) := by
  by_cases h : r = 0
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, eq_comm, decide_eq_false_iff_not]
    exact fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
theorem sub_zero {n : Nat} (a b : BitVec n) : (a - b == 0) = decide (a.toNat = b.toNat) := by
  have h1 := a.isLt; have h2 := b.isLt
  rw [beq_zero, BitVec.toNat_sub]; congr 1; apply propext
  constructor
  · intro e
    by_cases c : a.toNat < b.toNat
    · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
    · rw [show 2 ^ n - b.toNat + a.toNat = a.toNat - b.toNat + 2 ^ n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e; omega
  · intro e; rw [e, Nat.sub_add_cancel (Nat.le_of_lt h2)]; exact Nat.mod_self _
theorem shr_eq (x : BitVec 64) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
/-- The low `n` bits, by a mask. -/
theorem mask_low (x : BitVec 64) {n : Nat} (h : n < 64) : (x &&& ((1 : BitVec 64) <<< n - 1)).toNat = x.toNat % 2 ^ n := by
  have l : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have p : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have e : ((1 : BitVec 64) <<< n - 1).toNat = 2 ^ n - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1 : BitVec 64).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt l]; omega
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod]
/-- The signed conditions after a compare. -/
theorem slt_eq (a b : BitVec 64) : ((a - b).msb != subOverflow a b (a - b)) = slt a.toNat b.toNat := by
  have h1 := a.isLt; have h2 := b.isLt
  rw [slt_def]
  simp only [subOverflow, BitVec.msb_eq_decide, BitVec.toNat_sub]
  by_cases c1 : 2 ^ (64 - 1) ≤ a.toNat <;> by_cases c2 : 2 ^ (64 - 1) ≤ b.toNat <;>
    by_cases c3 : 2 ^ (64 - 1) ≤ (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 <;> simp only [c1, c2, c3, decide_true, decide_false] <;> simp <;> omega

theorem csim (h : Rel W L P v0 v s) {k : Asm.Cond} {c b} (e : holds s k = some b) (t : ctrans k = some c) : eval c v = some b := by
  have hz := h.zf; have hc := h.cf
  cases k <;> cases t <;> simp only [holds, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
  · exact hz _ e
  · obtain ⟨z, e, rfl⟩ := e; simp [eval, hz _ e]
  · exact hc _ e
  · obtain ⟨z, e, rfl⟩ := e; simp [eval, hc _ e]
  · obtain ⟨c, e, z, e', rfl⟩ := e; simp [eval, hc _ e, hz _ e']
  · obtain ⟨c, e, z, e', rfl⟩ := e; simp [eval, hc _ e, hz _ e']
  · obtain ⟨g, o, e1, e2, rfl⟩ := h.lf _ e; simp [eval, e1, e2]
  · obtain ⟨l, e, rfl⟩ := e; obtain ⟨g, o, e1, e2, rfl⟩ := h.lf _ e; simp only [eval, e1, e2]; cases g <;> cases o <;> rfl
  · obtain ⟨l, e, z, e', rfl⟩ := e; obtain ⟨g, o, e1, e2, rfl⟩ := h.lf _ e; simp only [eval, e1, e2, hz _ e']; cases g <;> cases o <;> cases z <;> rfl
  · obtain ⟨l, e, z, e', rfl⟩ := e; obtain ⟨g, o, e1, e2, rfl⟩ := h.lf _ e; simp only [eval, e1, e2, hz _ e']; cases g <;> cases o <;> cases z <;> rfl
  · exact h.sf _ e
  · obtain ⟨z, e, rfl⟩ := e; simp [eval, h.sf _ e]

/-- **The link.** What `next` says of an allowed instruction is what Verified Garbage's machine does, without a fault. -/
theorem sim (X : Fixed W L P v0.rd v0.wr) (h : Rel W L P v0 v s) {i : I} (o : ok W s i) {j} (t : trans L i = some j) :
    ∃ v', vexec j v = some v' ∧ Rel W L P v0 v' (next W s i) := by
  have X' : Fixed W L P v.rd v.wr := by rw [h.k.1, h.k.2.1]; exact X
  cases i with
  | mov d x =>
    cases x with
    | r n =>
      simp only [trans] at t; split at t
      · next i hi =>
        split at t
        · next c =>
          untr ⟨q, hq, rfl⟩
          obtain ⟨rfl, i12⟩ := slot_eq hi
          obtain ⟨p, r⟩ := h.mr.sts X' c (slot_ea X' h c) (v.gpr q)
          refine ⟨_, by simp only [vexec, exec, State.store64, p, ite_true]; rfl, h.slot X.lay.2.2.1 i12 ?_⟩
          rw [h.g hq] at r; simp only [Mem.writeW, BitVec.setWidth_eq]; exact r
        · cases t
      · untr ⟨q, hq, y, hy, rfl⟩
        obtain ⟨w, e1, e2⟩ := src_eq X' h hy
        exact ⟨_, by simp only [vexec, exec, e1, Option.map_some], h.set hq e2⟩
    | i n =>
      simp only [trans] at t; split at t
      · next hn => untr ⟨q, hq, rfl⟩; exact ⟨_, rfl, h.set hq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn)⟩
      · cases t
  | zero d =>
    simp only [trans] at t; untr ⟨q, hq, p, hp, rfl⟩; cases hq.symm.trans hp
    refine ⟨_, by simp only [vexec, exec, execAlu, readSrc, Option.bind_some]; rfl, ?_⟩
    simp only [next]; rw [set_fl]
    exact h.nofl.set hq (by rw [BitVec.xor_self]; rfl)
  | lea d a => simp only [trans] at t; untr ⟨q, hq, m, hm, rfl⟩; exact ⟨_, rfl, h.set hq (ea_eq h hm)⟩
  | adds | clz | bic | mov8 | ldp | stp | xrol | xshr | madd | selz | ldp8 | stp8 | ldpp | ldi | globp | argp => cases t
  | rol d n k =>
    simp only [trans] at t; split at t
    · next c =>
      obtain ⟨rfl, c⟩ := c
      untr ⟨q, hq, rfl⟩
      simp only [next]; rw [set_fl]
      refine ⟨_, by simp only [vexec, exec, execShift, c, and_self, ite_true]; rfl, h.nofl.set hq ?_⟩
      rw [rol_link, h.g hq]
    · cases t
  | glob d o' =>
    simp only [trans] at t; untr ⟨q, hq, x, hx, rfl⟩
    obtain ⟨p, r⟩ := h.mr.ld X' (glob_ea X' h hx o) o (by decide)
    exact ⟨_, by simp only [vexec, State.load64, p, ite_true, Option.map_some], h.set hq (word8 r)⟩
  | addg d o' | mulg d o' =>
    simp only [trans] at t; untr ⟨q, hq, x, hx, rfl⟩
    obtain ⟨p, r⟩ := h.mr.ld X' (glob_ea X' h hx o) o (by decide)
    simp only [next]; rw [set_fl]
    refine ⟨_, by simp only [vexec, State.load64, p, ite_true, Option.map_some]; rfl, h.nofl.set hq ?_⟩
    first | rw [BitVec.toNat_add, word8 r, h.g hq] | rw [BitVec.toNat_mul, word8 r, h.g hq]
  | suba d i =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, rfl⟩
      have := X.top
      obtain ⟨p, r⟩ := h.mr.get X' c (sp_ea h (by omega))
      simp only [next]; rw [set_fl]
      refine ⟨_, by simp only [vexec, exec, execAlu, readSrc, State.load64, p, ite_true, Option.bind_some]; rfl, h.nofl.set hq ?_⟩
      rw [sub_toNat, h.g hq, word8 r]
    · cases t
  | add d n x =>
    simp only [trans] at t; split at t
    · next e =>
      subst e
      simp only [next]; rw [set_fl]
      split at t
      · next i q hi =>
        split at t
        · next c =>
          untr ⟨p, hp, rfl⟩
          obtain ⟨rfl, i12⟩ := slot_eq hi
          obtain ⟨p1, r1⟩ := h.mr.lds X' c (slot_ea X' h c)
          have r1 := word8 r1
          have R := h.mr.sts X' c (slot_ea X' h c) (v.mem.readW (v.ea (slotOp L i)) 64 + v.gpr p)
          refine ⟨_, by simp only [vexec, exec, execAluStore, arithFlags, State.load64, State.store64, State.setFlags, p1, R.1, ite_true, Option.bind_some]; rfl, h.nofl.slot X.lay.2.2.1 i12 ?_⟩
          have r2 := R.2
          rw [BitVec.toNat_add, r1, h.g hp] at r2
          simp only [Mem.writeW, BitVec.setWidth_eq, get_fls]; exact r2
        · cases t
      · untr ⟨q, hq, y, hy, rfl⟩
        obtain ⟨w, e1, e2⟩ := src_eq X' h hy
        exact ⟨_, by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl, h.nofl.set hq (by rw [BitVec.toNat_add, h.g hq, e2])⟩
    · cases t
  | decs d =>
    have z1 : (1 : BitVec 64).toNat = 1 := rfl
    simp only [trans] at t; split at t
    · next i hi =>
      split at t
      · next c =>
        cases t
        obtain ⟨rfl, i12⟩ := slot_eq hi
        obtain ⟨p1, r1⟩ := h.mr.lds X' c (slot_ea X' h c)
        have r1 := word8 r1
        have e : (v.mem.readW (v.ea (slotOp L i)) 64 - 1).toNat = (((s.get (slotR i) : Int) - 1) % W64).toNat := by rw [sub_toNat, r1, z1]; rfl
        have R := h.mr.sts X' c (slot_ea X' h c) (v.mem.readW (v.ea (slotOp L i)) 64 - 1)
        simp only [next]; rw [set_fls]
        refine ⟨_, by simp only [vexec, exec, execDecMem, State.load64, State.store64, State.setFlags, p1, R.1, ite_true, Option.bind_some]; rfl,
          (h.fls (c' := v.cf) (o := some (subOverflow (v.mem.readW (v.ea (slotOp L i)) 64) 1 (v.mem.readW (v.ea (slotOp L i)) 64 - 1))) (yes ?_) no no (yes ?_)).slot X.lay.2.2.1 i12 ?_⟩
        · rw [beq_zero, e]
        · rw [msb_neg, e]
        · have r2 := R.2
          rw [e] at r2
          simp only [Mem.writeW, BitVec.setWidth_eq, get_fls]; exact r2
      · cases t
    · untr ⟨q, hq, rfl⟩
      have e : (v.gpr q - 1).toNat = (((s.get d : Int) - 1) % W64).toNat := by rw [sub_toNat, h.g hq, z1]; rfl
      simp only [next]; rw [set_fls]
      exact ⟨_, rfl, (h.fls (yes (by rw [beq_zero, e])) no no (yes (by rw [msb_neg, e]))).set hq e⟩
  | addm d a =>
    simp only [trans] at t; untr ⟨q, hq, m, hm, rfl⟩
    obtain ⟨p, r⟩ := h.mr.ld X' (ea_eq h hm) o (by decide)
    simp only [next]; rw [set_fl]
    refine ⟨_, by simp only [vexec, exec, execAlu, readSrc, State.load64, p, ite_true, Option.bind_some]; rfl, h.nofl.set hq ?_⟩
    rw [BitVec.toNat_add, word8 r, h.g hq]
  | addst a r =>
    simp only [trans] at t; untr ⟨m, hm, q, hq, rfl⟩
    obtain ⟨p, r1⟩ := h.mr.ld X' (ea_eq h hm) o.1 (by decide)
    have R := h.mr.st X' (ea_eq h hm) o (by decide)
    simp only [next]; rw [show ∀ s : St, s.fl none none none = s.fls none none none none from fun _ => rfl, setm_fls]
    refine ⟨_, by simp only [vexec, exec, execAluStore, arithFlags, State.load64, State.store64, State.setFlags, p, R.1, ite_true, Option.bind_some]; rfl,
      h.nofl.store ?_⟩
    simp only [Mem.writeW, BitVec.setWidth_eq, get_fls]; refine R.2 _ _ fun j hj => byteOf_low ?_ hj
    have e : (v.mem.readW (v.ea m) 64 + v.gpr q).toNat = (le (s.mem a.k) (s.ea a) 8 + s.get r) % W64 := by rw [BitVec.toNat_add, word8 r1, h.g hq]
    exact e.trans (by omega)
  | subst a r =>
    simp only [trans] at t; untr ⟨m, hm, q, hq, rfl⟩
    obtain ⟨p, r1⟩ := h.mr.ld X' (ea_eq h hm) o.1 (by decide)
    have R := h.mr.st X' (ea_eq h hm) o (by decide)
    simp only [next]; rw [setm_fls]
    have e : (v.mem.readW (v.ea m) 64 - v.gpr q).toNat = (((le (s.mem a.k) (s.ea a) 8 : Nat) - (s.get r : Int)) % W64).toNat := by rw [sub_toNat, word8 r1, h.g hq]
    refine ⟨_, by simp only [vexec, exec, execAluStore, State.load64, State.store64, arithFlags, State.setFlags, p, R.1, ite_true, Option.bind_some]; rfl,
      (h.fls no no no (yes ?_)).store ?_⟩
    · rw [msb_neg, e]
    · simp only [Mem.writeW, BitVec.setWidth_eq, get_fls]; refine R.2 _ _ fun j hj => byteOf_low ?_ hj
      exact e.trans (by omega)
  | neg d n =>
    simp only [trans] at t; split at t
    · next c =>
      subst c; untr ⟨q, hq, rfl⟩
      simp only [next]; rw [set_fl]
      refine ⟨_, rfl, h.nofl.set hq ?_⟩
      rw [sub_toNat, h.g hq, show (0 : BitVec 64).toNat = 0 from rfl]; congr 2; omega
    · cases t
  | ubfx d n k w =>
    simp only [trans] at t; split at t
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      untr ⟨q, hq, p, hp, rfl⟩
      exact ⟨_, rfl, h.set hq ((field (v.gpr p) 0 8).trans (by rw [h.g hp]))⟩
    · split at t
      · next c =>
        obtain ⟨rfl, rfl, rfl⟩ := c
        untr ⟨q, hq, t⟩
        simp only [ah] at t; split at t
        case isFalse => cases t
        next c =>
        cases t
        refine ⟨_, by simp only [vexec, exec, execMovzxAh, c, ite_true]; rfl, h.set hq ?_⟩
        exact (mask_low _ (n := 8) (by decide)).trans (by rw [shr_eq, h.g (show reg .ax = some .rax from rfl)])
      · cases t
  | bextr d n m =>
    simp only [trans] at t; untr ⟨q, hq, p, hp, r, hr, rfl⟩
    simp only [next]; rw [set_fl]
    refine ⟨_, rfl, h.nofl.set hq ?_⟩
    rw [← h.g hr, ← h.g hp, ← shr_eq]; split
    · next c => exact mask_low _ c
    · next c => exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt c)))).symm
  | rolv d n m =>
    simp only [trans] at t; split at t
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      untr ⟨q, hq, rfl⟩
      simp only [next]; rw [set_fl]
      refine ⟨_, rfl, h.nofl.set hq ?_⟩
      rw [BitVec.toNat_rotateLeft, h.g hq, h.g (show reg .cx = some .rcx from rfl), Nat.mod_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    · cases t
  | ld8 d a =>
    simp only [trans] at t; untr ⟨q, hq, m, hm, rfl⟩
    obtain ⟨p, r⟩ := h.mr.ld X' (ea_eq h hm) o (by decide)
    refine ⟨_, by simp only [vexec, exec, State.load8, p, ite_true, Option.map_some]; rfl, h.set hq ?_⟩
    refine (low8 _ _).trans ?_
    rw [h.g hq, ← r]; simp [Mem.read]
  | prefetch a => simp only [trans] at t; untr ⟨m, hm, rfl⟩; exact ⟨_, rfl, h⟩
  | cmpm a n =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨m, hm, rfl⟩
      obtain ⟨p, r⟩ := h.mr.ld X' (ea_eq h hm) o (by decide)
      have r := word8 r
      refine ⟨_, by simp only [vexec, exec, State.load64, p, ite_true, Option.map_some]; rfl, h.fl (yes ?_) (yes ?_) fun b hb => ⟨_, _, rfl, rfl, ?_⟩⟩
      · rw [sub_zero, r, imm_eq c]
      · rw [r, imm_eq c]
      · rw [slt_eq, r, imm_eq c]; exact Option.some.inj hb
    · cases t
  | sub d n x | and d n x | or d n x | xor d n x =>
    simp only [trans] at t; split at t
    · next e =>
      subst e
      untr ⟨q, hq, y, hy, rfl⟩
      obtain ⟨w, e1, e2⟩ := src_eq X' h hy
      simp only [next]; rw [set_fl]
      refine ⟨_, by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl, h.nofl.set hq ?_⟩
      first
        | rw [BitVec.toNat_and, h.g hq, e2]
        | rw [BitVec.toNat_or, h.g hq, e2]
        | rw [BitVec.toNat_xor, h.g hq, e2]
        | (have := (v.gpr q).isLt; have := w.isLt; rw [BitVec.toNat_sub, ← h.g hq, ← e2]; omega)
    · cases t
  | inc d =>
    simp only [trans] at t; untr ⟨q, hq, rfl⟩
    refine ⟨_, rfl, ?_⟩
    simp only [next]; rw [set_fl]
    exact h.nofl.set hq (by rw [BitVec.toNat_add, h.g hq]; rfl)
  | dec d =>
    simp only [trans] at t; untr ⟨q, hq, rfl⟩
    refine ⟨_, rfl, ?_⟩
    simp only [next]; rw [set_fl]
    refine h.nofl.set hq ?_
    have := (v.gpr q).isLt
    rw [BitVec.toNat_sub, ← h.g hq, show (1 : BitVec 64).toNat = 1 from rfl]; omega
  | shl d n k | shr d n k =>
    simp only [trans] at t; split at t
    · next e =>
      obtain ⟨e, e'⟩ := e
      subst e
      untr ⟨q, hq, rfl⟩
      simp only [next]; rw [set_fl]
      refine ⟨_, by simp only [vexec, exec, execShift, e', and_self, ite_true]; rfl, h.nofl.set hq ?_⟩
      first | rw [BitVec.toNat_shiftLeft, h.g hq, Nat.shiftLeft_eq] | rw [BitVec.toNat_ushiftRight, h.g hq, Nat.shiftRight_eq_div_pow]
    · cases t
  | shlv d n m =>
    simp only [trans] at t; split at t
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      untr ⟨q, hq, rfl⟩
      refine ⟨_, rfl, ?_⟩
      simp only [next]; rw [set_fl]
      refine h.nofl.set hq ?_
      simp only [VarShiftOp.eval, BitVec.toNat_shiftLeft, h.g hq, h.g (show reg .cx = some .rcx from rfl), Nat.shiftLeft_eq]
    · cases t
  | shrv d n m =>
    simp only [trans] at t; split at t
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      untr ⟨q, hq, rfl⟩
      refine ⟨_, rfl, ?_⟩
      simp only [next]; rw [set_fl]
      refine h.nofl.set hq ?_
      simp only [VarShiftOp.eval, BitVec.toNat_ushiftRight, h.g hq, h.g (show reg .cx = some .rcx from rfl), Nat.shiftRight_eq_div_pow]
    · cases t
  | shlx d n m | shrx d n m =>
    simp only [trans] at t; untr ⟨q, hq, p, hp, r, hr, rfl⟩
    refine ⟨_, rfl, h.set hq ?_⟩
    simp only [ShiftxOp.var, VarShiftOp.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, h.g hp, h.g hr, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  | subs d n x =>
    simp only [trans] at t; split at t
    · next e =>
      subst e
      untr ⟨q, hq, y, hy, rfl⟩
      obtain ⟨w, e1, e2⟩ := src_eq X' h hy
      have g := h.g hq
      have e : (v.gpr q - w).toNat = (((s.get d : Int) - s.src x) % W64).toNat := by rw [sub_toNat, g, e2]
      simp only [next]; rw [set_fls]
      refine ⟨_, by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl, (h.fls (yes ?_) (yes ?_) (fun b hb => ⟨_, _, rfl, rfl, ?_⟩) (yes ?_)).set hq e⟩
      · rw [sub_zero, g, e2]
      · rw [g, e2]
      · rw [slt_eq, g, e2]; exact Option.some.inj hb
      · rw [msb_neg, e]
    · cases t
  | subm d a =>
    simp only [trans] at t; untr ⟨q, hq, m, hm, rfl⟩
    obtain ⟨p, r⟩ := h.mr.ld X' (ea_eq h hm) o (by decide)
    simp only [next]; rw [set_fl]
    refine ⟨_, by simp only [vexec, exec, execAlu, readSrc, State.load64, p, ite_true, Option.bind_some]; rfl, h.nofl.set hq ?_⟩
    have r' : (v.mem.readW (v.ea m) 64).toNat = le (s.mem a.k) (s.ea a) 8 := by simp only [Mem.readW, BitVec.setWidth_eq]; exact r
    have := (v.gpr q).isLt; have := (v.mem.readW (v.ea m) 64).isLt
    rw [BitVec.toNat_sub, ← r', ← h.g hq]; omega
  | mul d n x =>
    cases x with
    | r m =>
      simp only [trans] at t; split at t
      · next c =>
        subst c; untr ⟨q, hq, p, hp, rfl⟩
        simp only [next]; rw [set_fl]
        refine ⟨_, rfl, h.nofl.set hq ?_⟩
        show _ = s.get d * s.get m % W64
        rw [← h.g hp, ← h.g hq]; simp only [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.toNat_mul]
      · cases t
    | i k =>
      simp only [trans] at t; split at t
      · next c =>
        untr ⟨q, hq, p, hp, rfl⟩
        refine ⟨_, rfl, ?_⟩
        simp only [next]; rw [set_fl]
        refine h.nofl.set hq ?_
        rw [← BitVec.ofInt_toInt (x := (BitVec.ofNat 32 k).signExtend 64), ← h.g hp]
        simp only [BitVec.toInt_ofInt, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.toNat_mul, imm_eq c]
      · cases t
  | add32 d n m =>
    simp only [trans] at t; split at t
    · next e =>
      subst e
      untr ⟨q, hq, p, hp, rfl⟩
      simp only [next]; rw [set_fl]
      refine ⟨_, by simp only [vexec, exec, execAlu32, readSrc32, Option.bind_some]; rfl, h.nofl.set hq ?_⟩
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h.g hq, h.g hp]; omega
    · cases t
  | shr32 d n k =>
    simp only [trans] at t; split at t
    · next e =>
      obtain ⟨e, e'⟩ := e
      subst e
      untr ⟨q, hq, rfl⟩
      simp only [next]; rw [set_fl]
      refine ⟨_, by simp only [vexec, exec, execShift32, e', and_self, ite_true]; rfl, h.nofl.set hq ?_⟩
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, h.g hq, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega))
    · cases t
  | bzhi d n m =>
    simp only [trans] at t; untr ⟨q, hq, p, hp, r, hr, rfl⟩
    refine ⟨_, rfl, ?_⟩
    simp only [next]; rw [set_fl]
    refine h.nofl.set hq ?_
    rw [h.g hr]; split
    · next c => rw [mask_low _ c, h.g hp]
    · exact h.g hp
  | csel c d n m =>
    simp only [trans] at t; split at t
    · next e =>
      subst e
      untr ⟨k, hk, q, hq, p, hp, rfl⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp o
      have ev := csim h hb hk
      refine ⟨_, by simp only [vexec, exec, execCmov, readSrc, Option.bind_some, ev, Option.map_some]; rfl, ?_⟩
      simp only [next, hb, Option.some.injEq]
      cases b
      · have e : s.set d (s.get d) = s := by cases d <;> rfl
        simp only [Bool.false_eq_true, ite_false, e]; exact h
      · exact h.set hq (h.g hp)
    · cases t
  | bts d n =>
    simp only [trans] at t; untr ⟨q, hq, p, hp, rfl⟩
    refine ⟨_, rfl, ?_⟩
    simp only [next]; rw [set_fl]
    refine h.nofl.set hq ?_
    rw [BitVec.toNat_or, h.g hq, h.g hp, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1 : BitVec 64).toNat = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))]
  | ctz d n =>
    simp only [trans] at t; untr ⟨q, hq, p, hp, rfl⟩
    refine ⟨_, rfl, ?_⟩
    simp only [next]; rw [set_fl]
    exact h.nofl.set hq (by rw [ctz_link, h.g hp])
  | bsr d n =>
    simp only [trans] at t; untr ⟨q, hq, p, hp, rfl⟩
    have nz : v.gpr p ≠ 0 := fun e => o (by rw [← h.g hp, e]; rfl)
    refine ⟨_, by simp only [vexec, exec, execBitScan, nz, ite_false]; rfl, ?_⟩
    simp only [next]; rw [set_fl]
    exact h.nofl.set hq (by rw [bsr_link nz, h.g hp])
  | cmp a x =>
    simp only [trans] at t; split at t
    · next i n hi =>
      split at t
      · next c =>
        cases t
        obtain ⟨rfl, i12⟩ := slot_eq hi
        obtain ⟨p, r⟩ := h.mr.lds X' c.1 (slot_ea X' h c.1)
        have r := word8 r
        refine ⟨_, by simp only [vexec, exec, State.load64, p, ite_true, Option.map_some]; rfl, h.fl (yes ?_) (yes ?_) fun b hb => ⟨_, _, rfl, rfl, ?_⟩⟩
        · rw [sub_zero, r, imm_eq c.2]
        · rw [r, imm_eq c.2]
        · rw [slt_eq, r, imm_eq c.2]; exact Option.some.inj hb
      · cases t
    · untr ⟨p, hq, y, hy, rfl⟩
      obtain ⟨w, e1, e2⟩ := src_eq X' h hy
      refine ⟨_, by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl, ?_⟩
      have g := h.g hq
      refine h.fl (yes ?_) (yes ?_) fun b hb => ⟨_, _, rfl, rfl, ?_⟩
      · rw [sub_zero, g, e2]
      · rw [g, e2]
      · rw [slt_eq, g, e2]; exact Option.some.inj hb
  | cmpw a n =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨p, hq, rfl⟩
      refine ⟨_, rfl, h.fl (yes ?_) no no⟩
      rw [sub_zero, c, BitVec.toNat_setWidth, h.g hq]
    · cases t
  | tst a =>
    simp only [trans] at t; untr ⟨p, hq, q, hp, rfl⟩; cases hq.symm.trans hp
    refine ⟨_, by simp only [vexec, exec, execAlu, readSrc, Option.bind_some]; rfl, h.fl (yes ?_) no fun b hb => ⟨_, _, rfl, rfl, ?_⟩⟩
    · rw [beq_zero, BitVec.and_self, h.g hq]
    · have := (v.gpr p).isLt; rw [h.g hq] at this
      rw [BitVec.and_self, ← Option.some.inj hb, BitVec.msb_eq_decide, h.g hq, Bool.bne_false, slt_def]; exact decide_eq_decide.mpr (by omega)
  | ld w d a =>
    match w, t, o with
    | 1, t, o | 2, t, o | 4, t, o | 8, t, o =>
      simp only [trans] at t; untr ⟨q, hq, m, hm, rfl⟩
      obtain ⟨p, r⟩ := h.mr.ld X' (ea_eq h hm) o (by decide)
      have l1 := le_lt1 (s.mem a.k) (s.ea a); have l2 := le_lt2 (s.mem a.k) (s.ea a); have l4 := le_lt (s.mem a.k) (s.ea a) 4; have l8 := le_lt8 (s.mem a.k) (s.ea a)
      refine ⟨_, by simp only [vexec, exec, readSrc, readSrc32, State.load8, State.load16, State.load32, State.load64, p, ite_true]; rfl, h.set hq ?_⟩
      first
        | (rw [BitVec.toNat_setWidth, ← r]; simp [Mem.read]; omega)
        | (simp only [Mem.readW, BitVec.toNat_setWidth]; rw [r]; omega)
    | 16, t, o =>
      simp only [trans] at t; untr ⟨q, hq, m, hm, rfl⟩
      obtain ⟨p, r⟩ := h.mr.ld X' (ea_eq h hm) o (by decide)
      refine ⟨_, by simp only [vexec, exec, State.load128, p, ite_true, Option.map_some]; rfl, h.setv hq ?_⟩
      simp only [Mem.readW, BitVec.setWidth_eq]; exact r
  | ldsw d a =>
    simp only [trans] at t; untr ⟨q, hq, m, hm, rfl⟩
    obtain ⟨p, r⟩ := h.mr.ld X' (ea_eq h hm) o (by decide)
    refine ⟨_, by simp only [vexec, exec, State.load16, p, ite_true]; rfl, h.set hq ?_⟩
    rw [sx16_link]; simp only [Mem.readW, BitVec.setWidth_eq]; rw [r]
  | st w a n =>
    match w, t, o with
    | 1, t, o | 2, t, o | 4, t, o | 8, t, o =>
      simp only [trans] at t; untr ⟨m, hm, q, hq, rfl⟩
      obtain ⟨p, r⟩ := h.mr.st X' (ea_eq h hm) o (by decide)
      refine ⟨_, by simp only [vexec, exec, State.store8, State.store16, State.store32, State.store64, p, ite_true]; rfl,
        h.store (r _ _ fun j hj => byteOf_low ?_ hj)⟩
      simp only [BitVec.toNat_setWidth, h.g hq] <;> omega
    | 16, t, o =>
      simp only [trans] at t; untr ⟨m, hm, q, hq, rfl⟩
      obtain ⟨p, r⟩ := h.mr.st X' (ea_eq h hm) o (by decide)
      refine ⟨_, by simp only [vexec, exec, State.store128, p, ite_true]; rfl, h.store (r _ _ fun j hj => byteOf_low ?_ hj)⟩
      rw [BitVec.toNat_setWidth, h.x hq]
  | arg d i =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, rfl⟩
      have := X.top
      obtain ⟨p, r⟩ := h.mr.get X' c (sp_ea h (by omega))
      refine ⟨_, by simp only [vexec, exec, readSrc, State.load64, p, ite_true]; rfl, h.set hq ?_⟩
      simp only [Mem.readW, BitVec.setWidth_eq]; exact r
    · cases t
  | ret x =>
    have ea := sp_ea h (k := 8 * L.args) (by have := X.top; omega)
    cases x with
    | r n =>
      simp only [trans] at t; split at t
      · next z =>
        untr ⟨q, hq, rfl⟩
        obtain ⟨p, r⟩ := h.mr.ret X' z (by decide) ea (v.gpr q)
        rw [h.g hq] at r
        refine ⟨_, by simp only [vexec, exec, State.store64, p, ite_true]; rfl, ?_⟩
        simp only [Mem.writeW, BitVec.setWidth_eq]
        exact ⟨fun {r q} hr => (h.g hr).trans (by cases r <;> rfl), r, h.zf, h.cf, h.lf, h.sf, fun {r q} hr => (h.x hr).trans (by cases r <;> rfl), h.gl, h.sp, h.k⟩
      · cases t
    | i n =>
      simp only [trans] at t; split at t
      · next hn =>
        cases t
        obtain ⟨p, r⟩ := h.mr.ret X' hn.2 (by decide) ea ((BitVec.ofNat 32 n).signExtend 64)
        rw [imm_eq hn.1] at r
        refine ⟨_, by simp only [vexec, exec, State.store64, p, ite_true]; rfl, ?_⟩
        simp only [Mem.writeW, BitVec.setWidth_eq]
        exact ⟨fun {r q} hr => (h.g hr).trans (by cases r <;> rfl), r, h.zf, h.cf, h.lf, h.sf, fun {r q} hr => (h.x hr).trans (by cases r <;> rfl), h.gl, h.sp, h.k⟩
      · cases t
  | retb x =>
    have ea := sp_ea h (k := 8 * L.args) (by have := X.top; omega)
    cases x with
    | r n => cases t
    | i n =>
      simp only [trans] at t; split at t
      · next hn =>
        cases t
        obtain ⟨p, r⟩ := h.mr.ret X' hn.2 (by decide) ea (BitVec.ofNat 8 n)
        rw [BitVec.toNat_ofNat] at r
        refine ⟨_, by simp only [vexec, exec, State.store8, p, ite_true]; rfl, ?_⟩
        simp only [Mem.writeW, BitVec.setWidth_eq]
        exact ⟨fun {r q} hr => (h.g hr).trans (by cases r <;> rfl), r, h.zf, h.cf, h.lf, h.sf, fun {r q} hr => (h.x hr).trans (by cases r <;> rfl), h.gl, h.sp, h.k⟩
      · cases t

/-- A machine of the proof's model that describes `v`. -/
def absSt (v : State) (rt : Nat) (sl : Nat → Nat) : St where
  ax := (v.gpr .rax).toNat
  bx := (v.gpr .rbx).toNat
  cx := (v.gpr .rcx).toNat
  dx := (v.gpr .rdx).toNat
  si := (v.gpr .rsi).toNat
  di := (v.gpr .rdi).toNat
  r8 := (v.gpr .r8).toNat
  r9 := (v.gpr .r9).toNat
  r10 := (v.gpr .r10).toNat
  r11 := (v.gpr .r11).toNat
  r12 := (v.gpr .r12).toNat
  r13 := (v.gpr .r13).toNat
  r14 := (v.gpr .r14).toNat
  r15 := (v.gpr .r15).toNat
  t1 := 0
  t2 := 0
  t3 := 0
  t4 := 0
  f0 := sl 0
  f1 := sl 1
  f2 := sl 2
  f3 := sl 3
  f4 := sl 4
  f5 := sl 5
  f6 := sl 6
  f7 := sl 7
  f8 := sl 8
  f9 := sl 9
  f10 := sl 10
  f11 := sl 11
  bp := (v.gpr .rbp).toNat
  v0 := (v.xmm .xmm0).toNat
  v1 := (v.xmm .xmm1).toNat
  zf := none
  cf := none
  lf := none
  sf := none
  m0 := flat v.mem
  m1 := flat v.mem
  m2 := flat v.mem
  m3 := flat v.mem
  m4 := flat v.mem
  m5 := flat v.mem
  m6 := flat v.mem
  m7 := flat v.mem
  m8 := flat v.mem
  m9 := flat v.mem
  rt := rt
/-- **A run of the proof's machine is one of Verified Garbage's**, that starts with the arguments and the regions of `W` in memory. -/
theorem run_vg {Lab : Type} {code : Lab → List (Ln Lab)} (all : Whole (one L) ctrans code) {l : Lab} {Q : St → Prop} {v : State}
    (hP : (v.gpr .rsp).toNat + L.sp = P) (X : Fixed W L P v.rd v.wr)
    (args : ∀ i, i < L.args → (v.mem.read (BitVec.ofNat 64 (P + 8 * i)) 8).toNat = W.arg i)
    (r : ∀ s : St, s.mem = (fun _ => flat v.mem) → Run code W Q (code l) s)
    (gl : ∀ x, L.glob = some x → (v.syms x).toNat = W.base .k9 := by intro x h; cases h) :
    VRun vexec eval (vcode L code) (fun t => ∃ u, Q u ∧ (∃ sl, MRel W L P v.mem t.mem u.mem u.rt sl) ∧ t.gpr .rsp = v.gpr .rsp) (vcode L code l) v := by
  have h : Rel W L P v v (absSt v (v.mem.read (BitVec.ofNat 64 (P + 8 * L.args)) L.res).toNat fun i => (v.mem.read (BitVec.ofNat 64 (P - L.sp + L.low + 8 * i)) 8).toNat) :=
    ⟨fun {r q} hr => by cases r <;> cases hr <;> rfl, by
      have m := MRel.start (P := P) args
      refine ⟨fun k a h1 h2 => ?_, m.arg, m.rt, m.same, fun i hi => (m.frm i hi).trans ?_⟩
      · refine Eq.trans ?_ (m.bytes k a h1 h2); cases k <;> rfl
      · have : i < 12 := by have := X.lay; omega
        match i, this with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl, no, no, no, no, fun {r q} hr => by cases r <;> cases hr <;> rfl, gl, hP, ⟨rfl, rfl, rfl⟩⟩
  exact (Run.link (R := Rel W L P v) (fun h o t => by
      obtain ⟨j, t', rfl⟩ := Option.map_eq_some_iff.mp t
      obtain ⟨v', e, r⟩ := sim X h o t'
      exact ⟨v', by simp only [many, e, Option.bind_some], r⟩) (fun h e t => csim h e t) all (r _ (funext fun k => by cases k <;> rfl)) h (all _)).mono
    fun t ⟨u, q, g⟩ => ⟨u, q, ⟨_, g.mr⟩, g.k.2.2⟩
/-- The two kinds of processor. -/
def kind (bmi2 : Bool) : Huff.V := if bmi2 then .bmi2 else .amd64
end Zstd.AMD64
