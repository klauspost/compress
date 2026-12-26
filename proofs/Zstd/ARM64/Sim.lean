import Zstd.ARM64.Vg
/-! Each step of the proof's machine is one or two of Verified Garbage's arm64 machine, so that a run of the one is a run of the
other: `run_vg`, at the end. -/
set_option linter.unusedSimpArgs false
namespace Zstd.ARM64
open Zstd.Asm
open VG hiding Byte
open VG.AArch64 hiding Cond

/-- What the slots hold. Those that no register names hold anything, which is what is in memory. -/
def slots (L : Lay) (P : Nat) (s : St) (mem : Mem) (i : Nat) : Nat :=
  if i = 0 then s.f8 else if i = 1 then s.f9 else if i = 9 then s.f10 else (mem.read (BitVec.ofNat 64 (P - L.sp + L.low + 8 * i)) 8).toNat
/-- `s` describes the machine `v`, which began as `v0`. Go's arguments are at `P`. -/
structure Rel (W : World) (L : Lay) (P : Nat) (v0 v : State) (s : St) : Prop where
  g : ∀ {r q}, reg r = some q → (v.gpr q).toNat = s.get r
  x : ∀ {r q}, vreg r = some q → (v.v q).toNat = s.get r
  mr : MRel W L P v0.mem v.mem s.mem s.rt (slots L P s v.mem)
  zf : ∀ b, s.zf = some b → v.zf = b
  cf : ∀ b, s.cf = some b → v.c = !b
  lf : ∀ b, s.lf = some b → (v.nf != v.vf) = b
  sf : ∀ b, s.sf = some b → v.nf = b
  gl : ∀ x, L.glob = some x → (v.syms x).toNat = W.base .k9
  sp : v.sp.toNat + L.sp = P
  k : v.rd = v0.rd ∧ v.wr = v0.wr ∧ v.sp = v0.sp ∧ ∀ q, (∀ r, reg r ≠ some q) → q ≠ tmp → v.gpr q = v0.gpr q

variable {W : World} {L : Lay} {P : Nat} {v0 v : State} {s : St}

theorem slots_of {m : K → Nat → Asm.Byte} {rt : Nat} {f : Nat → Nat} {mem mem0 : Mem} (r : MRel W L P mem0 mem m rt f) (h : f 0 = s.f8 ∧ f 1 = s.f9 ∧ f 9 = s.f10) :
    MRel W L P mem0 mem m rt (slots L P s mem) :=
  ⟨r.bytes, r.arg, r.rt, r.same, fun i hi => by
    unfold slots
    by_cases c : i = 0
    · subst c; rw [ite_eq_left rfl, ← h.1]; exact r.frm _ hi
    by_cases c' : i = 1
    · subst c'; rw [ite_eq_right c, ite_eq_left rfl, ← h.2.1]; exact r.frm _ hi
    by_cases c'' : i = 9
    · subst c''; rw [ite_eq_right c, ite_eq_right c', ite_eq_left rfl, ← h.2.2]; exact r.frm _ hi
    rw [ite_eq_right c, ite_eq_right c', ite_eq_right c'']⟩
theorem slots_named {mem : Mem} : slots L P s mem 0 = s.f8 ∧ slots L P s mem 1 = s.f9 ∧ slots L P s mem 9 = s.f10 := ⟨rfl, rfl, rfl⟩
theorem slot_eq {r : R} {i : Nat} (h : slot r = some i) (mem : Mem) : slots L P s mem i = s.get r := by cases r <;> cases h <;> rfl

theorem reg_inj {a b : R} {p q : Reg} (h : reg a = some p) (h' : reg b = some q) : p = q ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by subst e; exact Option.some.inj (h.symm.trans h')⟩
  subst e; cases a <;> cases h <;> cases b <;> first | rfl | cases h'
theorem reg_tmp {a : R} {q : Reg} (h : reg a = some q) : ¬ q = tmp := by cases a <;> cases h <;> decide
theorem reg_slot {a : R} {q : Reg} (h : reg a = some q) (n : Nat) : (s.set a n).f8 = s.f8 ∧ (s.set a n).f9 = s.f9 ∧ (s.set a n).f10 = s.f10 := by
  cases a <;> cases h <;> exact ⟨rfl, rfl, rfl⟩
theorem vreg_inj {a b : R} {p q : VReg} (h : vreg a = some p) (h' : vreg b = some q) : p = q ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by subst e; exact Option.some.inj (h.symm.trans h')⟩
  subst e; cases a <;> cases h <;> cases b <;> first | rfl | cases h'
theorem reg_vreg {a b : R} {p : Reg} {q : VReg} (h : reg a = some p) (h' : vreg b = some q) : ¬ b = a := by
  rintro rfl; cases b <;> cases h <;> cases h'
/-- The assembler's own register says nothing. -/
theorem Rel.tmp (h : Rel W L P v0 v s) {w : BitVec 64} : Rel W L P v0 (v.write .x tmp w) s :=
  ⟨fun {r q} hr => by simp only [State.write, reg_tmp hr, ite_false]; exact h.g hr, h.x, h.mr, h.zf, h.cf, h.lf, h.sf, h.gl, h.sp, ⟨h.k.1, h.k.2.1, h.k.2.2.1,
    fun q hq ht => by simp only [State.write, ht, ite_false]; exact h.k.2.2.2 q hq ht⟩⟩
/-- A result in a register, of 32 or 64 bits. -/
theorem Rel.set (h : Rel W L P v0 v s) {d : R} {q : Reg} (hd : reg d = some q) {z : Size} {w : BitVec z.bits} {n : Nat} (e : w.toNat = n) :
    Rel W L P v0 (v.write z q w) (s.set d n) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := set_same s d n
  refine ⟨fun {r p} hr => ?_, fun hr => by rw [get_set, ite_eq_right (reg_vreg hd hr)]; exact h.x hr,
    by rw [c1, c2]; obtain ⟨a1, a2, a3⟩ := reg_slot (s := s) hd n; exact slots_of h.mr (by rw [a1, a2, a3]; exact slots_named),
    c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf, h.gl, h.sp, ⟨h.k.1, h.k.2.1, h.k.2.2.1, fun p hp hq => ?_⟩⟩
  · rw [get_set]; simp only [State.write, reg_inj hr hd]; split
    · have := w.isLt
      rw [BitVec.toNat_setWidth, e, Nat.mod_eq_of_lt]
      cases z <;> simp only [Size.bits] at this <;> omega
    · exact h.g hr
  · have : ¬ p = q := fun e => hp d (e ▸ hd)
    simp only [State.write, this, ite_false]; exact h.k.2.2.2 p hp hq
/-- A result in a vector register. -/
theorem Rel.setv (h : Rel W L P v0 v s) {d : R} {q : VReg} (hd : vreg d = some q) {w : BitVec 128} {n : Nat} (e : w.toNat = n) :
    Rel W L P v0 (v.setV q w) (s.set d n) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := set_same s d n
  refine ⟨fun hr => by rw [get_set, ite_eq_right (fun e => reg_vreg hr hd e.symm)]; exact h.g hr, fun {r p} hr => ?_,
    by rw [c1, c2]; exact slots_of h.mr (by cases d <;> cases hd <;> exact slots_named), c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf, h.gl, h.sp, h.k⟩
  rw [get_set]; simp only [State.setV, vreg_inj hr hd]; split
  · exact e
  · exact h.x hr
theorem Rel.fls (h : Rel W L P v0 v s) {z c l g : Option Bool} {n z' c' o : Bool} (hz : ∀ b, z = some b → z' = b)
    (hc : ∀ b, c = some b → c' = !b) (hl : ∀ b, l = some b → (n != o) = b) (hs : ∀ b, g = some b → n = b) :
    Rel W L P v0 { v with c := c', nf := n, zf := z', vf := o } (s.fls z c l g) :=
  ⟨fun {r q} hr => (h.g hr).trans (by cases r <;> rfl), fun {r q} hr => (h.x hr).trans (by cases r <;> rfl), h.mr, hz, hc, hl, hs, h.gl, h.sp, h.k⟩
theorem no {p : Bool → Prop} : ∀ b, none = some b → p b := fun _ q => by cases q
theorem yes {a b : Bool} (h : b = a) : ∀ c, some a = some c → b = c := fun _ e => h.trans (Option.some.inj e)
theorem yes' {a b : Bool} (h : b = !a) : ∀ c, some a = some c → b = !c := fun _ e => h.trans (by rw [Option.some.inj e])
theorem Rel.fl (h : Rel W L P v0 v s) {z c l : Option Bool} {n z' c' o : Bool} (hz : ∀ b, z = some b → z' = b)
    (hc : ∀ b, c = some b → c' = !b) (hl : ∀ b, l = some b → (n != o) = b) : Rel W L P v0 { v with c := c', nf := n, zf := z', vf := o } (s.fl z c l) := h.fls hz hc hl no
/-- Flags left undefined say nothing. -/
theorem Rel.nofl (h : Rel W L P v0 v s) : Rel W L P v0 v (s.fl none none none) := h.fl no no no
theorem Rel.store (h : Rel W L P v0 v s) {mem : Mem} {k : K} {m : Nat → Asm.Byte}
    (mr : MRel W L P v0.mem mem (fun j => if j = k then m else s.mem j) s.rt (slots L P s v.mem)) : Rel W L P v0 { v with mem := mem } (s.setm k m) := by
  obtain ⟨c0, c2, c3, c4, c5, c6, c1⟩ := setm_same s k m
  exact ⟨fun {r q} hr => (h.g hr).trans (c0 r).symm, fun {r q} hr => (h.x hr).trans (c0 r).symm,
    by rw [c1, c2]; exact slots_of mr (by cases k <;> exact slots_named), c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf, h.gl, h.sp, h.k⟩
theorem Rel.setrt (h : Rel W L P v0 v s) {mem : Mem} {n : Nat} (mr : MRel W L P v0.mem mem s.mem n (slots L P s v.mem)) : Rel W L P v0 { v with mem := mem } { s with rt := n } :=
  ⟨fun {r q} hr => (h.g hr).trans (by cases r <;> rfl), fun {r q} hr => (h.x hr).trans (by cases r <;> rfl), slots_of (s := { s with rt := n }) mr slots_named, h.zf, h.cf, h.lf, h.sf, h.gl, h.sp, h.k⟩
theorem slot_ea (X : Fixed W L P rd wr) (h : Rel W L P v0 v s) {i : Nat} (hi : i < L.slots) :
    (v.sp + BitVec.ofNat 64 (slotO L i)).toNat = P - L.sp + L.low + 8 * i := by
  have := h.sp; have := X.lay; have := X.top
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [slotO]; omega

/-! ### Addresses -/
/-- The address that `Acc` names from the register `b`. -/
def Acc.at (v : State) (b : Reg) : Acc → Addr | .u o => v.gpr b + BitVec.ofNat 64 o | .r m k => v.gpr b + v.gpr m <<< k | .neg o => v.gpr b - BitVec.ofNat 64 o | .pos o => v.gpr b + BitVec.ofNat 64 o
theorem acc_eq (h : Rel W L P v0 v s) {a : Adr} {w : Nat} {b : Reg} {c : Acc} (hb : reg a.b = some b) (e : acc w a = some c) :
    (c.at v b).toNat = s.ea a ∧ (∀ o, c = .u o → o % w = 0 ∧ o < 4096 * w) ∧ (∀ o, c = .neg o → 1 ≤ o ∧ o ≤ 256) ∧ ∀ o, c = .pos o → o < 256 := by
  obtain ⟨k, b', x, d, n, z⟩ := a
  have g := h.g hb
  cases x with
  | some x =>
    simp only [acc] at e; split at e
    · next q =>
      obtain ⟨rfl, rfl⟩ := q
      simp only [Option.map_eq_some_iff] at e; obtain ⟨m, hm, rfl⟩ := e
      refine ⟨?_, (fun o q => by cases q), (fun o q => by cases q), fun o q => by cases q⟩
      have := h.g hm
      simp only [Acc.at, St.ea, St.idx, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, g, this]
      cases z <;> simp only [Sc.log, Asm.Sc.mul] <;> omega
    · cases e
  | none =>
    simp only [acc] at e; split at e
    · next q =>
      obtain ⟨rfl, q⟩ := q
      cases e
      refine ⟨?_, (fun o e => by cases e; exact q), (fun o e => by cases e), fun o e => by cases e⟩
      simp only [Acc.at, St.ea, St.idx, BitVec.toNat_add, BitVec.toNat_ofNat, g]; cases z <;> simp only [Asm.Sc.mul] <;> omega
    · split at e
      · next q =>
        obtain ⟨rfl, q⟩ := q
        cases e
        refine ⟨?_, (fun o e => by cases e), (fun o e => by cases e; exact q), fun o e => by cases e⟩
        have := (v.gpr b).isLt; rw [g] at this
        simp only [Acc.at, St.ea, St.idx, BitVec.toNat_sub, BitVec.toNat_ofNat, g]; cases z <;> simp only [Asm.Sc.mul] <;> omega
      · split at e
        · next q =>
          obtain ⟨rfl, q⟩ := q
          cases e
          refine ⟨?_, (fun o e => by cases e), (fun o e => by cases e), fun o e => by cases e; exact q⟩
          simp only [Acc.at, St.ea, St.idx, BitVec.toNat_add, BitVec.toNat_ofNat, g]; cases z <;> simp only [Asm.Sc.mul] <;> omega
        · cases e

/-! ### Numbers -/
theorem rx (v : State) (r : Reg) : v.read .x r = v.gpr r := by simp only [State.read, Size.bits, BitVec.setWidth_eq]
theorem of_lt {n : Nat} (hn : n < 4096) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
theorem dec_zero {w : Nat} (r : BitVec w) : decide (r = 0) = decide (r.toNat = 0) := by
  congr 1; exact propext ⟨fun h => by rw [h]; simp, fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
/-- The flags of `a - b`. -/
theorem sub_fl {a b : BitVec 64} : decide (a + ~~~b + BitVec.ofNat 64 true.toNat = 0) = decide (a.toNat = b.toNat) ∧
    decide (2 ^ 64 ≤ a.toNat + (~~~b).toNat + true.toNat) = !decide (a.toNat < b.toNat) ∧ a + ~~~b + BitVec.ofNat 64 true.toNat = a - b := by
  have e : a + ~~~b + BitVec.ofNat 64 true.toNat = a - b := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; rfl
  have h1 := a.isLt; have h2 := b.isLt
  refine ⟨?_, ?_, e⟩
  · rw [e, dec_zero, BitVec.toNat_sub]; congr 1; apply propext; omega
  · rw [BitVec.toNat_not, ← decide_not]; congr 1; apply propext; simp only [Bool.toNat_true]; omega
/-- The signed conditions after a compare. -/
theorem slt_eq (a b : BitVec 64) : ((a + ~~~b + BitVec.ofNat 64 true.toNat).msb !=
      decide ((a + ~~~b + BitVec.ofNat 64 true.toNat).toInt ≠ a.toInt + (~~~b).toInt + true.toNat)) = slt a.toNat b.toNat := by
  rw [slt_def]
  have h1 := a.isLt; have h2 := b.isLt
  have e : (a + ~~~b + BitVec.ofNat 64 true.toNat).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by
    rw [sub_fl.2.2, BitVec.toNat_sub]
  have i : ∀ x : BitVec 64, (x.toNat < 9223372036854775808 ∧ x.toInt = x.toNat) ∨ (9223372036854775808 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 18446744073709551616) := by
    intro x; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have i1 := i a; have i2 := i (~~~b); have i3 := i (a + ~~~b + BitVec.ofNat 64 true.toNat)
  rw [BitVec.toNat_not] at i2; rw [e] at i3
  rw [BitVec.msb_eq_decide, e]
  generalize (a + ~~~b + BitVec.ofNat 64 true.toNat).toInt = u at *
  generalize a.toInt = x at *; generalize (~~~b).toInt = y at *
  have m : ∀ x : Nat, x < 18446744073709551616 → (x < 9223372036854775808 ∧ (x + 9223372036854775808) % W64 = x + 9223372036854775808) ∨
      (9223372036854775808 ≤ x ∧ (x + 9223372036854775808) % W64 = x - 9223372036854775808) := by omega
  have m1 := m _ h1; have m2 := m _ h2
  have m3 : (b.toNat ≤ a.toNat ∧ (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat) ∨
    (a.toNat < b.toNat ∧ (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = 18446744073709551616 - b.toNat + a.toNat) := by omega
  generalize (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = z at *
  generalize (a.toNat + 9223372036854775808) % W64 = z1 at *; generalize (b.toNat + 9223372036854775808) % W64 = z2 at *
  simp only [Bool.toNat_true, ne_eq, decide_not]
  by_cases p : 2 ^ (64 - 1) ≤ z <;> by_cases q : u = x + y + (1 : Nat) <;>
    by_cases r : z1 < z2 <;> simp only [p, q, r, decide_true, decide_false] <;>
    first | rfl | (exfalso; omega)
theorem cmp_rel (h : Rel W L P v0 v s) {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    Rel W L P v0 (v.flagsAdd (w := 64) a (~~~b) true) (s.fl (some (decide (x = y))) (some (decide (x < y))) (some (slt x y))) := by
  subst ha hb
  exact h.fl (yes sub_fl.1) (yes' sub_fl.2.1) fun c hc => (slt_eq _ _).trans (Option.some.inj hc)
theorem cmp_rels (h : Rel W L P v0 v s) {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    Rel W L P v0 (v.flagsAdd (w := 64) a (~~~b) true) (s.fls (some (decide (x = y))) (some (decide (x < y))) (some (slt x y)) (some (isNeg (((x : Int) - y) % W64).toNat))) := by
  subst ha hb
  exact h.fls (yes sub_fl.1) (yes' sub_fl.2.1) (fun c hc => (slt_eq _ _).trans (Option.some.inj hc)) (yes (by rw [sub_fl.2.2, msb_neg, sub_toNat]))
/-- A signed offset of 9 bits. -/
theorem off9 (a : BitVec 64) {o : Nat} (h : o ≤ 256) : a + (BitVec.ofInt 9 (-(o : Int))).signExtend 64 = a - BitVec.ofNat 64 o := by
  rw [BitVec.sub_eq_add_neg]; congr 1
  refine BitVec.eq_of_toInt_eq ?_
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, ← BitVec.ofInt_natCast, ← BitVec.ofInt_neg, BitVec.toInt_ofInt]
  simp only [Int.bmod]; omega
theorem off9' (a : BitVec 64) {o : Nat} (h : o < 256) : a + (BitVec.ofInt 9 (o : Int)).signExtend 64 = a + BitVec.ofNat 64 o := by
  congr 1
  refine BitVec.eq_of_toInt_eq ?_
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  simp only [Int.bmod]; omega
/-- How many bytes an access of a size is. -/
theorem msize_eq {w : Nat} {z : MemSize} (h : msize w = some z) : w = z.bytes ∧ z.bytes ≤ 8 := by
  unfold msize at h; split at h <;> cases h <;> exact ⟨rfl, by decide⟩

theorem csim (h : Rel W L P v0 v s) {k : Asm.Cond} {c b} (e : holds s k = some b) (t : cond k = some c) : c.holds v = b := by
  have hz := h.zf; have hc := h.cf
  cases k <;> cases t <;> simp only [holds, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
  · simp [CondCode.holds, hz _ e]
  · obtain ⟨z, e, rfl⟩ := e; simp [CondCode.holds, hz _ e]
  · simp [CondCode.holds, hc _ e]
  · obtain ⟨z, e, rfl⟩ := e; simp [CondCode.holds, hc _ e]
  · obtain ⟨c, e, z, e', rfl⟩ := e; simp [CondCode.holds, hc _ e, hz _ e']
  · obtain ⟨c, e, z, e', rfl⟩ := e; simp [CondCode.holds, hc _ e, hz _ e']
  · have l := h.lf _ e; subst l; rfl
  · obtain ⟨l, e, rfl⟩ := e; have l := h.lf _ e; subst l; simp only [CondCode.holds]; cases v.nf <;> cases v.vf <;> rfl
  · obtain ⟨l, e, z, e', rfl⟩ := e; have l := h.lf _ e; subst l; simp only [CondCode.holds, hz _ e']; cases v.nf <;> cases v.vf <;> cases z <;> rfl
  · obtain ⟨l, e, z, e', rfl⟩ := e; have l := h.lf _ e; subst l; simp only [CondCode.holds, hz _ e']; cases v.nf <;> cases v.vf <;> cases z <;> rfl
  · exact h.sf _ e
  · obtain ⟨z, e, rfl⟩ := e; simp [CondCode.holds, h.sf _ e]

/-- The same of a branch, which can also have a condition on a register. -/
theorem bsim (h : Rel W L P v0 v s) {k : Asm.Cond} {c b} (e : holds s k = some b) (t : ctrans k = some c) : eval c v = some b := by
  unfold ctrans at t; split at t
  · next r i =>
    split at t
    · next i64 =>
      untr ⟨q, hq, rfl⟩
      simp only [holds, Option.some.injEq] at e; subst e
      simp only [eval, i64, ite_true, Option.some.injEq]
      rw [rx, ← h.g hq, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, ← decide_not]
      exact decide_eq_decide.mpr (by omega)
    · cases t
  · next r =>
    untr ⟨q, hq, rfl⟩
    simp only [holds, Option.some.injEq] at e; subst e
    simp only [eval, Option.some.injEq]; rw [rx, ← h.g hq, bne, Bool.beq_eq_decide_eq, ← decide_not]
    exact decide_eq_decide.mpr (not_congr ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq e⟩)
  all_goals cases t; exact congrArg some (csim h e rfl)

/-! ### Loads and stores -/
theorem ldI_ok (h : Rel W L P v0 v s) {d : R} {b q : Reg} (hq : reg d = some q) {w n : Nat} {c : Acc} {j} (t : ldI w q b c = some j)
    (u : (∀ o, c = .u o → o % w = 0 ∧ o < 4096 * w) ∧ (∀ o, c = .neg o → 1 ≤ o ∧ o ≤ 256) ∧ ∀ o, c = .pos o → o < 256) (pr : InRegions (v.rd ++ v.wr) (c.at v b) w) (r : (v.mem.read (c.at v b) w).toNat = n) :
    ∃ v', vexec j v = some v' ∧ Rel W L P v0 v' (s.set d n) := by
  have l := (v.mem.read (c.at v b) w).isLt; rw [r] at l
  cases c with
  | pos => cases t
  | neg o =>
    have uo := u.2.1 o rfl
    simp only [Acc.at] at pr r
    simp only [ldI, Option.bind_eq_some_iff, Option.some.injEq] at t; obtain ⟨z, hz, rfl⟩ := t
    obtain ⟨rfl, z8⟩ := msize_eq hz
    refine ⟨_, by simp only [vexec, exec, off9 _ uo.2, State.load, pr, ite_true, Option.map_some]; rfl, h.set (z := .x) hq ?_⟩
    rw [BitVec.toNat_setWidth, r]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (show 8 * z.bytes ≤ 64 by omega)))
  | u o =>
    have u := u.1 o rfl
    simp only [Acc.at] at pr r
    simp only [ldI] at t; split at t <;> cases t <;>
    · refine ⟨_, by simp only [vexec, exec, Size.bytes, addr, u, and_self, State.load, pr, ite_true, Option.bind_some, Option.map_some]; rfl, h.set hq ?_⟩
      rw [BitVec.toNat_setWidth]; (first | rw [r] | (simp only [Size.bytes, r])); exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le l (by decide))
  | r m k =>
    simp only [Acc.at] at pr r
    simp only [ldI, Option.bind_eq_some_iff] at t; obtain ⟨z, hz, t⟩ := t
    obtain ⟨rfl, z8⟩ := msize_eq hz
    have e : ∃ b', VI.vg (.ldrR z q b m b') = j ∧ (if b' = true then z.log else 0) = k := by
      split at t
      · next c => exact ⟨false, Option.some.inj t, c.symm⟩
      · split at t
        · next c => exact ⟨true, Option.some.inj t, c.symm⟩
        · cases t
    obtain ⟨b, rfl, e⟩ := e
    refine ⟨_, by simp only [vexec, exec, addrR, e, State.load, pr, ite_true, Option.map_some]; rfl, h.set (z := .x) hq ?_⟩
    rw [BitVec.toNat_setWidth, r]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (show 8 * z.bytes ≤ 64 by omega)))
/-- The same for a vector register. -/
theorem ldV_ok (h : Rel W L P v0 v s) {d : R} {q : VReg} {b : Reg} (hq : vreg d = some q) {n : Nat} {c : Acc} {j} (t : ldV q b c = some j)
    (u : (∀ o, c = .u o → o % 16 = 0 ∧ o < 4096 * 16) ∧ (∀ o, c = .neg o → 1 ≤ o ∧ o ≤ 256) ∧ ∀ o, c = .pos o → o < 256)
    (pr : InRegions (v.rd ++ v.wr) (c.at v b) 16) (r : (v.mem.read (c.at v b) 16).toNat = n) : ∃ v', vexec j v = some v' ∧ Rel W L P v0 v' (s.set d n) := by
  cases c with
  | r => cases t
  | u o =>
    have u := u.1 o rfl
    simp only [Acc.at] at pr r
    cases t; exact ⟨_, by simp only [vexec, exec, addr, u, and_self, State.load, pr, ite_true, Option.bind_some, Option.map_some], h.setv hq r⟩
  | neg o =>
    have u := u.2.1 o rfl
    simp only [Acc.at] at pr r
    cases t; exact ⟨_, by simp only [vexec, exec, off9 _ u.2, State.load, pr, ite_true, Option.map_some], h.setv hq r⟩
  | pos o =>
    have u := u.2.2 o rfl
    simp only [Acc.at] at pr r
    cases t; exact ⟨_, by simp only [vexec, exec, off9' _ u, State.load, pr, ite_true, Option.map_some], h.setv hq r⟩
/-- A store of a vector register. -/
theorem stV_ok (h : Rel W L P v0 v s) {b : Reg} {q : VReg} {k : K} {m : Nat → Asm.Byte} {c : Acc} {j} (t : stV q b c = some j)
    (u : (∀ o, c = .u o → o % 16 = 0 ∧ o < 4096 * 16) ∧ (∀ o, c = .neg o → 1 ≤ o ∧ o ≤ 256) ∧ ∀ o, c = .pos o → o < 256)
    (pr : InRegions v.wr (c.at v b) 16) (r : MRel W L P v0.mem (v.mem.write (c.at v b) 16 (v.v q)) (fun j => if j = k then m else s.mem j) s.rt (slots L P s v.mem)) :
    ∃ v', vexec j v = some v' ∧ Rel W L P v0 v' (s.setm k m) := by
  cases c with
  | r => cases t
  | u o =>
    have u := u.1 o rfl
    simp only [Acc.at] at pr r
    cases t; exact ⟨_, by simp only [vexec, exec, addr, u, and_self, State.store, pr, ite_true, Option.bind_some], h.store r⟩
  | neg o =>
    have u := u.2.1 o rfl
    simp only [Acc.at] at pr r
    cases t; exact ⟨_, by simp only [vexec, exec, off9 _ u.2, State.store, pr, ite_true], h.store r⟩
  | pos o =>
    have u := u.2.2 o rfl
    simp only [Acc.at] at pr r
    cases t; exact ⟨_, by simp only [vexec, exec, off9' _ u, State.store, pr, ite_true], h.store r⟩
theorem msize_pos {w : Nat} {q b : Reg} {c : Acc} {j} (t : ldI w q b c = some j ∨ stI w q b c = some j) : 0 < w := by
  cases w with
  | zero => rcases t with t | t <;> cases c <;> simp [ldI, stI, msize] at t
  | succ => omega

local macro "nm" t:ident : tactic => `(tactic| simp only [trans, bind, Option.bind_eq_some_iff, Option.some.injEq] at $t:ident)
theorem const_ok (h : Rel W L P v0 v s) {d : R} {q : Reg} (hq : reg d = some q) {n : Nat} {j} (t : const q n = some j) :
    ∃ v', vexec j v = some v' ∧ Rel W L P v0 v' (s.set d n) := by
  simp only [const] at t
  split at t
  · next c => cases t; subst c; exact ⟨_, rfl, h.set (z := .x) hq rfl⟩
  · split at t
    · next c =>
      cases t
      obtain ⟨c0, c1, c2⟩ := of_decide_eq_true c
      refine ⟨_, by simp only [vexec, exec, c1, ite_true]; rfl, h.set (z := .x) hq ?_⟩
      rw [c2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt c0
    split at t
    · next c =>
      cases t
      refine ⟨_, by simp only [vexec, exec, Size.bits, Nat.mul_zero, show 0 < 64 by decide, ite_true]; rfl, h.set (z := .x) hq ?_⟩
      simp only [Size.bits, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · split at t
      · next c =>
        cases t
        refine ⟨_, by simp only [vexec, exec, Size.bits, Nat.mul_zero, show 0 < 64 by decide, ite_true]; rfl, h.set (z := .x) hq ?_⟩
        simp only [Size.bits, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · cases t

theorem trans_ld {w : Nat} (h : w ≠ 16) {d : R} {a : Adr} : trans L (.ld w d a) = (do ldI w (← reg d) (← reg a.b) (← acc w a)) := by
  unfold trans; split <;> first | (exfalso; simp_all; done) | simp_all
theorem trans_st {w : Nat} (h : w ≠ 16) {n : R} {a : Adr} : trans L (.st w a n) = (do stI w (← reg n) (← reg a.b) (← acc w a)) := by
  unfold trans; split <;> first | (exfalso; simp_all; done) | simp_all

/-- Where a place in the variable of Go's is. -/
theorem glob_ea (X : Fixed W L P rd wr) (h : Rel W L P v0 v s) {x : String} (hx : L.glob = some x) {o w : Nat} (r : Rd W .k9 (W.base .k9 + o) w) :
    (v.syms x + BitVec.ofNat 64 o).toNat = W.base .k9 + o := by
  have := h.gl x hx; have := X.hi .k9; have := r.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
/-- Two loads of 8 bytes, one behind the other. -/
theorem pair8 (X : Fixed W L P v.rd v.wr) (h : Rel W L P v0 v s) {k : K} {a : Addr} {n : Nat} (e : a.toNat = n) (o : Rd W k n 16) :
    InRegions (v.rd ++ v.wr) a 8 ∧ (v.mem.read a 8).toNat = le (s.mem k) n 8 ∧
    InRegions (v.rd ++ v.wr) (a + 8) 8 ∧ (v.mem.read (a + 8) 8).toNat = le (s.mem k) (n + 8) 8 := by
  have hh := X.hi k; have o1 := o.1; have o2 := o.2
  obtain ⟨p1, r1⟩ := h.mr.ld X (w := 8) e ⟨o1, by omega⟩ (by decide)
  obtain ⟨p2, r2⟩ := h.mr.ld X (k := k) (a := a + 8) (n := n + 8) (w := 8) (by bv_omega) ⟨by omega, by omega⟩ (by decide)
  exact ⟨p1, r1, p2, r2⟩
/-- **The link.** What `next` says of an allowed instruction is what Verified Garbage's machine does, without a fault. -/
theorem sim (X : Fixed W L P v0.rd v0.wr) (h : Rel W L P v0 v s) {i : I} (o : ok W s i) {j} (t : trans L i = some j) :
    ∃ v', vexec j v = some v' ∧ Rel W L P v0 v' (next W s i) := by
  have X' : Fixed W L P v.rd v.wr := by rw [h.k.1, h.k.2.1]; exact X
  cases i with
  | mov d x =>
    cases x with
    | r n =>
      simp only [trans] at t; split at t
      · next i _ hi =>
        split at t
        · next c =>
          obtain ⟨c, c8, c9⟩ := c
          untr ⟨q, hq, rfl⟩
          have R := h.mr.sts X' c (slot_ea X' h c) (v.gpr q)
          refine ⟨_, by simp only [vexec, exec, c8, c9, and_self, State.store, R.1, ite_true]; rfl, ?_⟩
          simp only [rx, Size.bits, BitVec.setWidth_eq, next, St.src]
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := set_same s d (s.get n)
          have ne : reg d = none ∧ vreg d = none := by cases d <;> first | exact ⟨rfl, rfl⟩ | cases hi
          refine ⟨fun hr => by rw [get_set, ite_eq_right (fun e => by rw [e, ne.1] at hr; cases hr)]; exact h.g hr,
            fun hr => by rw [get_set, ite_eq_right (fun e => by rw [e, ne.2] at hr; cases hr)]; exact h.x hr,
            by rw [c1, c2]; refine slots_of R.2 ?_; rw [h.g hq]; cases d <;> cases hi <;> exact ⟨rfl, rfl, rfl⟩, c3 ▸ h.zf, c4 ▸ h.cf, c5 ▸ h.lf, c6 ▸ h.sf, h.gl, h.sp, h.k⟩
        · cases t
      · next i _ hi =>
        split at t
        · next c =>
          obtain ⟨c, c8, c9⟩ := c
          untr ⟨q, hq, rfl⟩
          have R := h.mr.lds X' c (slot_ea X' h c)
          refine ⟨_, by simp only [vexec, exec, c8, c9, and_self, State.load, R.1, ite_true, Option.map_some]; rfl, h.set (z := .x) hq ?_⟩
          rw [BitVec.toNat_setWidth, R.2, slot_eq hi]; have := BitVec.isLt (v.mem.read (v.sp + BitVec.ofNat 64 (slotO L i)) 8)
          rw [R.2, slot_eq hi] at this; exact Nat.mod_eq_of_lt this
        · cases t
      · untr ⟨q, hq, p, hp, rfl⟩; exact ⟨_, rfl, h.set hq (by rw [rx]; exact h.g hp)⟩
    | i n => nm t; obtain ⟨q, hq, t⟩ := t; exact const_ok h hq t
  | zero | lea | inc | dec | bts | bsr | cmpw | ctz | shlx | shrx | subm | bzhi | decs | addm | addst | subst | bextr | rolv | ld8 | cmpm | globp | addg | mulg | suba => cases t
  | rol d n k =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, rfl⟩
      refine ⟨_, by simp only [vexec, exec, Size.bits, show 64 - k < 64 by omega, ite_true]; rfl, (h.set (z := .x) hq ?_).nofl⟩
      rw [rx]; exact (ror_link _ c).trans (by rw [h.g hp])
    · cases t
  | xrol d n m k =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, r, hr, rfl⟩
      refine ⟨_, by simp only [vexec, exec, Size.bits, show 64 - k < 64 by omega, ite_true]; rfl, h.set (z := .x) hq ?_⟩
      rw [rx, rx]; exact (BitVec.toNat_xor ..).trans (by rw [show (BitVec.rotateRight (v.gpr r) (64 - k)).toNat = _ from ror_link _ c, h.g hp, h.g hr])
    · cases t
  | xshr d n m k =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, r, hr, rfl⟩
      refine ⟨_, by simp only [vexec, exec, RegShift.eval, Size.bits, c, ite_true]; rfl, h.set (z := .x) hq ?_⟩
      rw [rx, rx]; exact (BitVec.toNat_xor ..).trans (by rw [BitVec.toNat_ushiftRight, h.g hp, h.g hr, Nat.shiftRight_eq_div_pow])
    · cases t
  | madd d n m a =>
    nm t; obtain ⟨q, hq, p, hp, r, hr, x, hx, rfl⟩ := t
    refine ⟨_, rfl, h.set (z := .x) hq ?_⟩
    rw [rx, rx, rx, BitVec.toNat_add, BitVec.toNat_mul, h.g hp, h.g hr, h.g hx]; exact Nat.add_mod_mod ..
  | selz c d n =>
    nm t; obtain ⟨q, hq, p, hp, k, hk, rfl⟩ := t
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp o
    refine ⟨_, rfl, h.set (z := .x) hq ?_⟩
    simp only [csim h hb hk, hb, Option.some.injEq]
    cases b
    · rfl
    · simp only [ite_true, rx, h.g hp]
  | glob d o' =>
    nm t; obtain ⟨q, hq, x, hx, rfl⟩ := t
    obtain ⟨p, r⟩ := h.mr.ld X' (glob_ea X' h hx o) o (by decide)
    refine ⟨_, by simp only [vexec, State.load, p, ite_true, Option.map_some]; rfl, h.tmp.set (z := .x) hq ?_⟩
    rw [BitVec.toNat_setWidth, r]; exact Nat.mod_eq_of_lt (le_lt8 ..)
  | argp d e i =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, rfl⟩
      have := X.lay; have := h.sp; have := X.top
      have ne : q ≠ p := fun e => c.1 ((reg_inj hq hp).mp e)
      obtain ⟨p1, r1⟩ := h.mr.get X' (i := i) (by omega) (a := v.sp + BitVec.ofNat 64 (L.sp + 8 * i)) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      obtain ⟨p2, r2⟩ := h.mr.get X' (i := i + 1) c.2.1 (a := v.sp + BitVec.ofNat 64 (L.sp + 8 * i) + 8) (by bv_omega)
      refine ⟨_, by simp only [vexec, exec, ne, ne_eq, not_false_eq_true, show (L.sp + 8 * i) % 8 = 0 ∧ L.sp + 8 * i ≤ 504 from ⟨by omega, c.2.2⟩, and_self, State.load, p1, p2, ite_true, Option.bind_some, Option.map_some]; rfl,
        (h.set (z := .x) hq ?_).set (z := .x) hp ?_⟩
      · rw [BitVec.toNat_setWidth, r1]; exact Nat.mod_eq_of_lt (r1 ▸ BitVec.isLt _)
      · rw [BitVec.toNat_setWidth, r2]; exact Nat.mod_eq_of_lt (r2 ▸ BitVec.isLt _)
    · cases t
  | ldp8 d e a =>
    nm t; obtain ⟨c, hc, t⟩ := t
    split at t
    case h_2 => cases t
    next o' =>
    split at t
    case isFalse => cases t
    next c8 =>
    nm t; obtain ⟨q, hq, r, hr, p, hp, rfl⟩ := t
    have ⟨ha, hu⟩ := acc_eq h hp hc
    have hu := hu.1 _ rfl
    simp only [Acc.at] at ha
    have ne : q ≠ r := fun e => c8.2 ((reg_inj hq hr).mp e)
    obtain ⟨p1, r1, p2, r2⟩ := pair8 X' h ha o
    refine ⟨_, by simp only [vexec, exec, ne, ne_eq, not_false_eq_true, hu.1, c8.1, and_self, ite_true, State.load, p1, p2, Option.bind_some, Option.map_some]; rfl,
      (h.set (z := .x) hq ?_).set (z := .x) hr ?_⟩
    · rw [BitVec.toNat_setWidth, r1]; exact Nat.mod_eq_of_lt (le_lt8 ..)
    · rw [BitVec.toNat_setWidth, r2]; exact Nat.mod_eq_of_lt (le_lt8 ..)
  | ldpp d e k b =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, r, hr, p, hp, rfl⟩
      have n1 : q ≠ r := fun e => c.1 ((reg_inj hq hr).mp e)
      have n2 : q ≠ p := fun e => c.2.1 ((reg_inj hq hp).mp e)
      have n3 : r ≠ p := fun e => c.2.2 ((reg_inj hr hp).mp e)
      obtain ⟨p1, r1, p2, r2⟩ := pair8 X' h (h.g hp) o
      refine ⟨_, by simp only [vexec, exec, n1, n2, n3, ne_eq, not_false_eq_true, and_self, ite_true, State.load, p1, p2, Option.bind_some, Option.map_some, show 16 % 8 = 0 ∧ 16 ≤ 504 by decide]; rfl,
        ((h.set (z := .x) hq ?_).set (z := .x) hr ?_).set (z := .x) hp ?_⟩
      · rw [BitVec.toNat_setWidth, r1]; exact Nat.mod_eq_of_lt (le_lt8 ..)
      · rw [BitVec.toNat_setWidth, r2]; exact Nat.mod_eq_of_lt (le_lt8 ..)
      · exact (BitVec.toNat_add ..).trans (by rw [h.g hp]; rfl)
    · cases t
  | ldi w d k b =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨z, hz, q, hq, p, hp, rfl⟩
      obtain ⟨rfl, z8⟩ := msize_eq hz
      have n1 : q ≠ p := fun e => c ((reg_inj hq hp).mp e)
      obtain ⟨p1, r1⟩ := h.mr.ld X' (h.g hp) o (by cases z <;> decide)
      refine ⟨_, by simp only [vexec, exec, n1, ne_eq, not_false_eq_true, show z.bytes < 256 by omega, and_self, ite_true, State.load, p1, Option.map_some]; rfl,
        (h.set (z := .x) hq ?_).set (z := .x) hp ?_⟩
      · rw [BitVec.toNat_setWidth, r1]
        exact Nat.mod_eq_of_lt (r1 ▸ Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (show 8 * z.bytes ≤ 64 by omega)))
      · exact (BitVec.toNat_add ..).trans (by rw [h.g hp, BitVec.toNat_ofNat]; exact Nat.add_mod_mod ..)
    · cases t
  | stp8 a d e =>
    nm t; obtain ⟨c, hc, t⟩ := t
    split at t
    case h_2 => cases t
    next o' =>
    split at t
    case isFalse => cases t
    next c8 =>
    nm t; obtain ⟨q, hq, r, hr, p, hp, rfl⟩ := t
    have ⟨ha, hu⟩ := acc_eq h hp hc
    have hu := hu.1 _ rfl
    simp only [Acc.at] at ha
    have hh := X.hi a.k
    obtain ⟨p1, r1⟩ := h.mr.st X' (w := 8) ha (⟨⟨o.1.1, by have := o.1.2; omega⟩, o.2⟩) (by decide)
    have r1 := h.store (r1 ((v.read .x q).setWidth 64) (byteOf (s.get d)) fun j hj => byteOf_low ((BitVec.toNat_setWidth ..).trans (by rw [h.g hq])) hj)
    obtain ⟨c0, c2, c3, c4, c5, c6, c1⟩ := setm_same s a.k (put (s.mem a.k) (s.ea a) 8 (byteOf (s.get d)))
    obtain ⟨p2, r2⟩ := r1.mr.st X' (k := a.k) (a := v.gpr p + BitVec.ofNat 64 o' + 8) (n := s.ea a + 8) (w := 8) (by have := o.1.2; bv_omega)
      (⟨⟨by have := o.1.1; omega, by have := o.1.2; omega⟩, o.2⟩) (by decide)
    have r2 := r1.store (r2 ((v.read .x r).setWidth 64) (byteOf (s.get e)) fun j hj => byteOf_low ((BitVec.toNat_setWidth ..).trans (by rw [h.g hr])) hj)
    refine ⟨_, by simp only [vexec, exec, hu.1, c8, and_self, ite_true, State.store, p1, p2, Option.bind_some]; rfl, ?_⟩
    simp only [next]
    have e1 : ∀ m m' : Nat → Asm.Byte, (s.setm a.k m).setm a.k m' = s.setm a.k m' := fun m m' => by cases a.k <;> rfl
    rw [show (s.setm a.k (put (s.mem a.k) (s.ea a) 8 (byteOf (s.get d)))).mem a.k = put (s.mem a.k) (s.ea a) 8 (byteOf (s.get d)) by cases a.k <;> rfl, e1] at r2; exact r2
  | neg d n =>
    nm t; obtain ⟨q, hq, p, hp, rfl⟩ := t
    refine ⟨_, rfl, (h.set (z := .x) hq ?_).nofl⟩
    rw [rx, BitVec.toNat_neg, h.g hp]
    have := (v.gpr p).isLt; rw [h.g hp] at this
    simp only [Size.bits]; omega
  | ubfx d n k w =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, rfl⟩
      refine ⟨_, by simp only [vexec, exec, c, and_self, ite_true]; rfl, h.set (z := .x) hq ?_⟩
      rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, rx, h.g hp, Nat.shiftRight_eq_div_pow]
      have := (v.gpr p).isLt; rw [h.g hp] at this
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) this))
    · cases t
  | mov8 d n =>
    nm t; obtain ⟨q, hq, p, hp, rfl⟩ := t
    refine ⟨_, by simp only [vexec, exec, show 1 ≤ 8 ∧ 0 + 8 ≤ 64 by decide, and_self, ite_true]; rfl, h.set (z := .x) hq ?_⟩
    refine (low8 (v.gpr q) _).trans ?_
    · rw [h.g hq, BitVec.extractLsb'_toNat, rx, h.g hp]; rfl
  | prefetch a =>
    nm t; obtain ⟨c, hc, t⟩ := t
    split at t
    · next o' =>
      nm t; obtain ⟨p, hp, rfl⟩ := t
      have := (acc_eq h hp hc).2.1 _ rfl
      exact ⟨_, by simp only [vexec, show o' % 8 = 0 ∧ o' < 32768 by omega, and_self, ite_true], h⟩
    · cases t
  | ldp d e a =>
    nm t; obtain ⟨c, hc, t⟩ := t
    split at t
    case h_2 => cases t
    next o' =>
    split at t
    case isFalse => cases t
    next c8 =>
    nm t; obtain ⟨q, hq, r, hr, p, hp, rfl⟩ := t
    have ⟨ha, hu⟩ := acc_eq h hp hc
    have hu := hu.1 _ rfl
    simp only [Acc.at] at ha
    obtain ⟨p1, r1⟩ := h.mr.ld X' (w := 16) ha (⟨o.1, by have := o.2; omega⟩) (by decide)
    have hh := X.hi a.k
    obtain ⟨p2, r2⟩ := h.mr.ld X' (k := a.k) (a := v.gpr p + BitVec.ofNat 64 o' + 16) (n := s.ea a + 16) (w := 16) (by have := o.2; bv_omega) (⟨by have := o.1; omega, by have := o.2; omega⟩) (by decide)
    have ne : q ≠ r := fun e => c8.2 ((vreg_inj hq hr).mp e)
    refine ⟨_, by simp only [vexec, exec, ne, ne_eq, not_false_eq_true, hu.1, c8.1, and_self, ite_true, State.load, p1, p2, Option.bind_some, Option.map_some], (h.setv hq r1).setv hr r2⟩
  | stp a d e =>
    nm t; obtain ⟨c, hc, t⟩ := t
    split at t
    case h_2 => cases t
    next o' =>
    split at t
    case isFalse => cases t
    next c8 =>
    nm t; obtain ⟨q, hq, r, hr, p, hp, rfl⟩ := t
    have ⟨ha, hu⟩ := acc_eq h hp hc
    have hu := hu.1 _ rfl
    simp only [Acc.at] at ha
    obtain ⟨p1, r1⟩ := h.mr.st X' (w := 16) ha (⟨⟨o.1.1, by have := o.1.2; omega⟩, o.2⟩) (by decide)
    have hh := X.hi a.k
    have r1 := h.store (r1 (v.v q) (byteOf (s.get d)) fun j hj => byteOf_low (by rw [h.x hq]; have := (v.v q).isLt; rw [h.x hq] at this; exact (Nat.mod_eq_of_lt this).symm) hj)
    obtain ⟨c0, c2, c3, c4, c5, c6, c1⟩ := setm_same s a.k (put (s.mem a.k) (s.ea a) 16 (byteOf (s.get d)))
    obtain ⟨p2, r2⟩ := r1.mr.st X' (k := a.k) (a := v.gpr p + BitVec.ofNat 64 o' + 16) (n := s.ea a + 16) (w := 16) (by have := o.1.2; bv_omega)
      (⟨⟨by have := o.1.1; omega, by have := o.1.2; omega⟩, o.2⟩) (by decide)
    have r2 := r1.store (r2 (v.v r) (byteOf (s.get e)) fun j hj => byteOf_low (by rw [h.x hr]; have := (v.v r).isLt; rw [h.x hr] at this; exact (Nat.mod_eq_of_lt this).symm) hj)
    refine ⟨_, by simp only [vexec, exec, hu.1, c8, and_self, ite_true, State.store, p1, p2, Option.bind_some]; rfl, ?_⟩
    simp only [next]
    have e1 : ∀ m m' : Nat → Asm.Byte, (s.setm a.k m).setm a.k m' = s.setm a.k m' := fun m m' => by cases a.k <;> rfl
    rw [show (s.setm a.k (put (s.mem a.k) (s.ea a) 16 (byteOf (s.get d)))).mem a.k = put (s.mem a.k) (s.ea a) 16 (byteOf (s.get d)) by cases a.k <;> rfl, e1] at r2; exact r2
  | add d n x | sub d n x =>
    cases x with
    | r m =>
      nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t
      refine ⟨_, rfl, (h.set (z := .x) hq ?_).nofl⟩
      first
        | (rw [BitVec.toNat_add, rx, rx, h.g hp, h.g hr]; rfl)
        | rw [rx, rx, sub_toNat, h.g hp, h.g hr]
    | i k =>
      simp only [trans] at t; split at t
      · next c =>
        untr ⟨q, hq, p, hp, rfl⟩
        refine ⟨_, by simp only [vexec, exec, c, ite_true]; rfl, (h.set (z := .x) hq ?_).nofl⟩
        first
          | (rw [BitVec.toNat_add, rx, h.g hp, of_lt c]; rfl)
          | rw [rx, sub_toNat, h.g hp, of_lt c]
      · cases t
  | adds d n m k =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, r, hr, rfl⟩
      refine ⟨_, by simp only [vexec, exec, RegShift.eval, Size.bits, c, ite_true]; rfl, (h.set (z := .x) hq ?_).nofl⟩
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, rx, rx, h.g hp, h.g hr, Nat.shiftLeft_eq]; simp only [Size.bits, Nat.add_mod_mod]
    · cases t
  | and d n x | or d n x | xor d n x =>
    cases x with
    | r m =>
      nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t
      refine ⟨_, rfl, (h.set (z := .x) hq ?_).nofl⟩
      first
        | exact (BitVec.toNat_and ..).trans (by rw [rx, rx, h.g hp, h.g hr])
        | exact (BitVec.toNat_or ..).trans (by rw [rx, rx, h.g hp, h.g hr])
        | exact (BitVec.toNat_xor ..).trans (by rw [rx, rx, h.g hp, h.g hr])
    | i k =>
      simp only [trans] at t; split at t
      · next c =>
        untr ⟨q, hq, p, hp, rfl⟩
        obtain ⟨c0, c1, c2⟩ := of_decide_eq_true c
        have e : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt c0
        refine ⟨_, by simp only [vexec, exec, c1, ite_true]; rfl, (h.set (z := .x) hq ?_).nofl⟩
        first
          | exact (BitVec.toNat_and ..).trans (by rw [c2, rx, h.g hp, e])
          | exact (BitVec.toNat_or ..).trans (by rw [c2, rx, h.g hp, e])
          | exact (BitVec.toNat_xor ..).trans (by rw [c2, rx, h.g hp, e])
      · cases t
  | shl d n k | shr d n k =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, rfl⟩
      refine ⟨_, by simp only [vexec, exec, Size.bits, c, ite_true]; rfl, (h.set (z := .x) hq ?_).nofl⟩
      first
        | exact (BitVec.toNat_shiftLeft ..).trans (by rw [rx, h.g hp, Nat.shiftLeft_eq]; rfl)
        | exact (BitVec.toNat_ushiftRight ..).trans (by rw [rx, h.g hp, Nat.shiftRight_eq_div_pow])
    · cases t
  | shlv d n m =>
    nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t
    refine ⟨_, by simp only [vexec, exec, RegShift.eval]; rfl, (h.set (z := .x) hq ?_).nofl⟩
    rw [rx, rx, BitVec.toNat_shiftLeft, h.g hp, h.g hr, Nat.shiftLeft_eq]; rfl
  | shrv d n m =>
    nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t
    refine ⟨_, by simp only [vexec, exec, RegShift.eval]; rfl, (h.set (z := .x) hq ?_).nofl⟩
    rw [rx, rx, BitVec.toNat_ushiftRight, h.g hp, h.g hr, Nat.shiftRight_eq_div_pow]
  | subs d n x =>
    have go : ∀ {q p : Reg} {b : BitVec 64} {y}, reg d = some q → reg n = some p → b.toNat = y →
        Rel W L P v0 (v.addWithCarry .x q (v.read .x p) (~~~b) true)
          ((s.set d ((((s.get n : Int) - y) % W64).toNat)).fls (some (decide (s.get n = y))) (some (decide (s.get n < y))) (some (slt (s.get n) y))
            (some (isNeg (((s.get n : Int) - y) % W64).toNat))) := by
      intro q p b y hq hp hb
      rw [set_fls]
      refine (cmp_rels h (by rw [rx]; exact h.g hp) hb).set (z := .x) hq ?_
      exact (congrArg _ sub_fl.2.2).trans (by rw [sub_toNat, rx, h.g hp, hb])
    cases x with
    | r m => nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t; exact ⟨_, rfl, go hq hp (by rw [rx]; exact h.g hr)⟩
    | i k =>
      simp only [trans] at t; split at t
      · next c => untr ⟨q, hq, p, hp, rfl⟩; exact ⟨_, by simp only [vexec, exec, c, ite_true], go hq hp (of_lt c)⟩
      · cases t
  | mul d n x =>
    cases x with
    | i => cases t
    | r m =>
      nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t
      refine ⟨_, rfl, (h.set (z := .x) hq ?_).nofl⟩
      rw [BitVec.toNat_mul, rx, rx, h.g hp, h.g hr]; rfl
  | add32 d n m =>
    nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t
    refine ⟨_, rfl, (h.set (z := .w) hq ?_).nofl⟩
    simp only [State.read, Size.bits]; rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h.g hp, h.g hr]; omega
  | shr32 d n k =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, p, hp, rfl⟩
      refine ⟨_, by simp only [vexec, exec, Size.bits, c, ite_true]; rfl, (h.set (z := .w) hq ?_).nofl⟩
      refine (BitVec.toNat_ushiftRight ..).trans ?_
      simp only [State.read, Size.bits]; rw [BitVec.toNat_setWidth, h.g hp, Nat.shiftRight_eq_div_pow]
    · cases t
  | bic d n m =>
    nm t; obtain ⟨q, hq, p, hp, r, hr, rfl⟩ := t
    refine ⟨_, rfl, (h.set (z := .x) hq ?_).nofl⟩
    refine (BitVec.toNat_and ..).trans ?_
    rw [rx, rx, BitVec.toNat_not, h.g hp, h.g hr]; rfl
  | csel c d n m =>
    nm t; obtain ⟨q, hq, p, hp, r, hr, k, hk, rfl⟩ := t
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp o
    refine ⟨_, rfl, h.set (z := .x) hq ?_⟩
    simp only [csim h hb hk, hb, Option.some.injEq]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, rx, h.g hp, h.g hr]
  | clz d n =>
    nm t; obtain ⟨q, hq, p, hp, rfl⟩ := t
    exact ⟨_, rfl, h.set (z := .x) hq (by rw [rx, clz_link, h.g hp])⟩
  | cmp a x =>
    cases x with
    | r b => nm t; obtain ⟨p, hp, q, hq, rfl⟩ := t; exact ⟨_, rfl, cmp_rel h (by rw [rx]; exact h.g hp) (by rw [rx]; exact h.g hq)⟩
    | i k =>
      simp only [trans] at t; split at t
      · next c =>
        untr ⟨p, hp, rfl⟩
        exact ⟨_, by simp only [vexec, exec, c, ite_true]; rfl, cmp_rel h (by rw [rx]; exact h.g hp) (of_lt c)⟩
      · cases t
  | tst a =>
    nm t; obtain ⟨p, hp, q, hq, rfl⟩ := t; cases hp.symm.trans hq
    refine ⟨_, rfl, h.fl (yes ?_) no fun b hb => ?_⟩
    · rw [dec_zero, BitVec.and_self, rx, h.g hp]
    · have := (v.gpr p).isLt; rw [h.g hp] at this
      rw [Bool.bne_false, BitVec.and_self, rx, BitVec.msb_eq_decide, ← Option.some.inj hb, slt_def, h.g hp]
      exact decide_eq_decide.mpr (by simp only [Size.bits]; omega)
  | ld w d a =>
    by_cases w16 : w = 16
    · subst w16
      nm t; obtain ⟨q, hq, p, hp, c, hc, t⟩ := t
      have ⟨ha, hu⟩ := acc_eq h hp hc
      obtain ⟨pr, r⟩ := h.mr.ld X' ha o (by decide)
      exact ldV_ok h hq t hu pr r
    rw [trans_ld w16] at t
    nm t; obtain ⟨q, hq, p, hp, c, hc, t⟩ := t
    have ⟨ha, hu⟩ := acc_eq h hp hc
    obtain ⟨pr, r⟩ := h.mr.ld X' ha o (msize_pos (.inl t))
    exact ldI_ok h hq t hu pr r
  | ldsw d a =>
    nm t; obtain ⟨c, hc, t⟩ := t
    split at t
    · next m =>
      nm t; obtain ⟨q, hq, p, hp, rfl⟩ := t
      obtain ⟨pr, r⟩ := h.mr.ld X' (acc_eq h hp hc).1 o (by decide)
      simp only [Acc.at] at pr r
      refine ⟨_, by simp only [vexec, exec, addrR, MemSize.log, State.load, pr, ite_true, Option.map_some]; rfl, h.set (z := .x) hq ?_⟩
      exact (sx16_link _).trans (congrArg sx16 r)
    · next k =>
      nm t; obtain ⟨q, hq, p, hp, rfl⟩ := t
      have ⟨ha, hu⟩ := acc_eq h hp hc
      have hu := hu.1 k rfl
      obtain ⟨pr, r⟩ := h.mr.ld X' ha o (by decide)
      simp only [Acc.at] at pr r
      refine ⟨_, by simp only [vexec, exec, addr, show k % 2 = 0 ∧ k < 4096 * 2 by omega, and_self, State.load, pr, ite_true, Option.bind_some, Option.map_some]; rfl, h.set (z := .x) hq ?_⟩
      exact (sx16_link _).trans (congrArg sx16 r)
    · cases t
  | st w a n =>
    by_cases w16 : w = 16
    · subst w16
      nm t; obtain ⟨q, hq, p, hp, c, hc, t⟩ := t
      have ⟨ha, hu⟩ := acc_eq h hp hc
      obtain ⟨pr, r⟩ := h.mr.st X' ha o (by decide)
      exact stV_ok h t hu pr (r (v.v q) (byteOf (s.get n)) fun j hj => byteOf_low (by rw [h.x hq]; have := (v.v q).isLt; rw [h.x hq] at this; exact (Nat.mod_eq_of_lt this).symm) hj)
    rw [trans_st w16] at t
    nm t; obtain ⟨q, hq, p, hp, c, hc, t⟩ := t
    have ⟨ha, hu⟩ := acc_eq h hp hc
    obtain ⟨pr, r⟩ := h.mr.st X' ha o (msize_pos (.inr t))
    have g := h.g hq
    cases c with
    | pos => cases t
    | neg o' =>
      have uo := hu.2.1 o' rfl
      simp only [Acc.at] at pr r
      simp only [stI, Option.bind_eq_some_iff, Option.some.injEq] at t; obtain ⟨z, hz, rfl⟩ := t
      obtain ⟨rfl, _⟩ := msize_eq hz
      refine ⟨_, by simp only [vexec, exec, off9 _ uo.2, State.store, pr, ite_true]; rfl, h.store (r _ _ fun j hj => byteOf_low ?_ hj)⟩
      simp only [BitVec.toNat_setWidth, rx, g]
    | r m k =>
      simp only [Acc.at] at pr
      simp only [stI, Option.bind_eq_some_iff] at t; obtain ⟨z, hz, t⟩ := t
      obtain ⟨rfl, _⟩ := msize_eq hz
      have e : ∃ b, VI.vg (.strR z q p m b) = j ∧ (if b = true then z.log else 0) = k := by
        split at t
        · next c => exact ⟨false, Option.some.inj t, c.symm⟩
        · split at t
          · next c => exact ⟨true, Option.some.inj t, c.symm⟩
          · cases t
      obtain ⟨b, rfl, e⟩ := e
      refine ⟨_, by simp only [vexec, exec, addrR, e, State.store, pr, ite_true]; rfl, h.store (r _ _ fun j hj => byteOf_low ?_ hj)⟩
      simp only [BitVec.toNat_setWidth, rx, g]
    | u o' =>
      have hu := hu.1 o' rfl
      simp only [Acc.at] at pr
      simp only [stI] at t; split at t <;> cases t <;>
      · refine ⟨_, by simp only [vexec, exec, Size.bytes, addr, hu, and_self, State.store, pr, ite_true, Option.bind_some]; rfl,
          h.store (r _ _ fun j hj => byteOf_low ?_ hj)⟩
        simp only [State.read, Size.bits, Size.bytes, BitVec.toNat_setWidth, g] <;> omega
  | arg d i =>
    simp only [trans] at t; split at t
    · next c =>
      untr ⟨q, hq, rfl⟩
      have := X.lay; have := h.sp; have := X.top
      have ho : (L.sp + 8 * i) % 8 = 0 ∧ L.sp + 8 * i < 32768 := by omega
      obtain ⟨p, r⟩ := h.mr.get X' c (a := v.sp + BitVec.ofNat 64 (L.sp + 8 * i)) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      refine ⟨_, by simp only [vexec, exec, ho, and_self, State.load, p, ite_true, Option.map_some]; rfl, h.set (z := .x) hq ?_⟩
      rw [BitVec.toNat_setWidth, r]; exact Nat.mod_eq_of_lt (r ▸ BitVec.isLt _)
    · cases t
  | ret x =>
    cases x with
    | i => cases t
    | r n =>
      simp only [trans] at t; split at t
      case isFalse => cases t
      next hr =>
      untr ⟨q, hq, rfl⟩
      have := X.lay; have := h.sp; have := X.top
      have ho : (L.sp + 8 * L.args) % 8 = 0 ∧ L.sp + 8 * L.args < 32768 := by omega
      obtain ⟨p, r⟩ := h.mr.ret X' hr (by decide) (a := v.sp + BitVec.ofNat 64 (L.sp + 8 * L.args)) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (v.gpr q)
      rw [h.g hq] at r
      refine ⟨_, by simp only [vexec, exec, ho, and_self, State.store, p, ite_true]; rfl, ?_⟩
      simp only [rx, BitVec.setWidth_eq]
      exact h.setrt r
  | retb x =>
    cases x with
    | i => cases t
    | r n =>
      simp only [trans] at t; split at t
      case isFalse => cases t
      next hr =>
      untr ⟨q, hq, rfl⟩
      have := X.lay; have := h.sp; have := X.top
      have ho : L.sp + 8 * L.args < 4096 := hr.2
      obtain ⟨p, r⟩ := h.mr.ret X' hr.1 (by decide) (a := v.sp + BitVec.ofNat 64 (L.sp + 8 * L.args)) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ((v.gpr q).setWidth 8)
      rw [BitVec.toNat_setWidth, h.g hq] at r
      refine ⟨_, by simp only [vexec, exec, ho, State.store, p, ite_true]; rfl, ?_⟩
      simp only [rx]
      exact h.setrt r

/-- A number of 32 bits, 16 at a time. -/
theorem movzk {n : Nat} (h : n < 4294967296) :
    ((((BitVec.ofNat 16 n).setWidth 64 <<< (16 * 0)) &&& ~~~((0xffff#64) <<< (16 * 1))) ||| (BitVec.ofNat 16 (n / 65536)).setWidth 64 <<< (16 * 1)).toNat = n := by
  refine Eq.trans (congrArg BitVec.toNat (a₂ := BitVec.ofNat 64 n) (BitVec.eq_of_getLsbD_eq fun i hi => ?_)) (by rw [BitVec.toNat_ofNat]; omega)
  simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi,
    show n / 65536 = n / 2 ^ 16 from rfl, Nat.testBit_div_two_pow]
  by_cases a : i < 16
  · simp [a]
  · by_cases b : i < 32
    · simp [a, show i - 16 < 16 by omega, show i - 16 + 16 = i by omega, show i - 16 < 64 by omega]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (show 2 ^ 32 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))
      simp [a, this, show ¬ i - 16 < 16 by omega]
/-- The same of a step that is several instructions. -/
theorem sims (X : Fixed W L P v0.rd v0.wr) (h : Rel W L P v0 v s) {i : I} (o : ok W s i) {js} (t : multi L i = some js) :
    ∃ v', many vexec js v = some v' ∧ Rel W L P v0 v' (next W s i) := by
  have X' : Fixed W L P v.rd v.wr := by rw [h.k.1, h.k.2.1]; exact X
  have single : ∀ {i : I}, ok W s i → (trans L i).map ([·]) = some js → ∃ v', many vexec js v = some v' ∧ Rel W L P v0 v' (next W s i) := by
    intro i o t
    obtain ⟨j, t', rfl⟩ := Option.map_eq_some_iff.mp t
    obtain ⟨v', e, r⟩ := sim X h o t'
    exact ⟨v', by simp only [many, e, Option.bind_some], r⟩
  unfold multi at t
  split at t
  · split at t
    · next w d a c =>
      obtain ⟨w1, c1, c2, c3, c4⟩ := of_decide_eq_true c
      obtain ⟨k, b, x, e, n, z⟩ := a
      cases x with
      | some => cases c1
      | none =>
        dsimp only at *; subst c2
        untr ⟨p, hp, q, hq, j, hj, rfl⟩
        have g := h.g hp
        have at' : ((Acc.u (4095 * w)).at (v.write .x tmp (v.read .x p + BitVec.ofNat _ (e - 4095 * w))) tmp).toNat = s.ea ⟨k, b, none, e, 0, z⟩ := by
          simp only [Acc.at, State.write, ite_true, rx, Size.bits, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat, g, St.ea, St.idx]
          cases z <;> simp only [Asm.Sc.mul] <;> omega
        obtain ⟨pr, r⟩ := h.tmp.mr.ld (a := (Acc.u (4095 * w)).at (v.write .x tmp (v.read .x p + BitVec.ofNat _ (e - 4095 * w))) tmp) X' at' o (by omega)
        obtain ⟨v', e1, r⟩ := ldI_ok h.tmp hq hj ⟨fun o q => by cases q; exact ⟨Nat.mul_mod_left .., by omega⟩, (fun o q => by cases q), fun o q => by cases q⟩ pr r
        exact ⟨v', by
          simp only [many, vexec, exec, show e - 4095 * w < 4096 by omega, ite_true, Option.bind_some]; exact Option.bind_eq_some_iff.mpr ⟨v', e1, rfl⟩, r⟩
    · exact single o t
  · split at t
    · exact single o t
    · next a n _ =>
      split at t
      · next c =>
        untr ⟨p, hp, rfl⟩
        refine ⟨_, by simp only [many, vexec, exec, Size.bits, Option.bind_some, show 16 * 0 < 64 by decide, show 16 * 1 < 64 by decide, ite_true]; rfl, ?_⟩
        refine cmp_rel (h.tmp.tmp) ?_ ?_
        · simp only [State.read, State.write, reg_tmp hp, ite_false, Size.bits, BitVec.setWidth_eq]; exact h.g hp
        · simp only [State.read, State.write, ite_true, Size.bits, BitVec.setWidth_eq]
          exact movzk c.1
      · cases t
  · next d n =>
    untr ⟨q, hq, p, hp, rfl⟩
    refine ⟨_, by simp only [many, vexec, exec, Option.bind_some]; rfl, ?_⟩
    have e : ((v.write .x q (v.read .x p).reverse).read .x q).clz.toNat = ctz (s.get n) := by
      have : (v.write .x q (v.read .x p).reverse).read .x q = (v.gpr p).reverse := by
        simp only [rx, State.write, ite_true, Size.bits, BitVec.setWidth_eq]
      rw [this, ← h.g hp, ← ctz_link, BitVec.ctz_eq_reverse_clz]
    have r := ((h.set (z := .x) (w := (v.read .x p).reverse) hq rfl).set (z := .x) hq e).nofl
    have q0 : (s.set d (v.read .x p).reverse.toNat).set d (ctz (s.get n)) = s.set d (ctz (s.get n)) := by cases d <;> rfl
    rw [q0] at r; exact r
  · next d e o' =>
    split at t
    · next c =>
      untr ⟨x, hx, q, hq, p, hp, rfl⟩
      have n1 : q ≠ p := fun e => c ((reg_inj hq hp).mp e)
      have ea : (v.syms x + BitVec.ofNat 64 o' + BitVec.ofNat 64 0).toNat = W.base .k9 + o' := by
        rw [show v.syms x + BitVec.ofNat 64 o' + BitVec.ofNat 64 0 = v.syms x + BitVec.ofNat 64 o' from BitVec.add_zero _]; exact glob_ea X' h hx o
      obtain ⟨p1, r1, p2, r2⟩ := pair8 X' h ea o
      refine ⟨_, by simp only [many, vexec, exec, n1, ne_eq, not_false_eq_true, State.write, ite_true, Size.bits, BitVec.setWidth_eq, State.load, p1, p2, Option.bind_some, Option.map_some,
        show 0 % 8 = 0 ∧ 0 ≤ 504 by decide, and_self]; rfl, (h.tmp.set (z := .x) hq ?_).set (z := .x) hp ?_⟩
      · exact r1
      · exact r2
    · cases t
  · exact single o t

/-- A machine of the proof's model that describes `v`. -/
def absSt (v : State) (rt : Nat) (sl : Nat → Nat) : St where
  ax := (v.gpr .x0).toNat
  cx := (v.gpr .x1).toNat
  dx := (v.gpr .x2).toNat
  bx := (v.gpr .x3).toNat
  si := (v.gpr .x5).toNat
  di := (v.gpr .x6).toNat
  r8 := (v.gpr .x7).toNat
  r9 := (v.gpr .x8).toNat
  r10 := (v.gpr .x9).toNat
  r11 := (v.gpr .x10).toNat
  r12 := (v.gpr .x11).toNat
  r13 := (v.gpr .x12).toNat
  r14 := (v.gpr .x13).toNat
  r15 := (v.gpr .x14).toNat
  t1 := (v.gpr .x15).toNat
  t2 := (v.gpr .x16).toNat
  t3 := (v.gpr .x4).toNat
  t4 := (v.gpr .x17).toNat
  f0 := (v.gpr .x19).toNat
  f1 := (v.gpr .x20).toNat
  f2 := (v.gpr .x21).toNat
  f3 := (v.gpr .x22).toNat
  f4 := (v.gpr .x23).toNat
  f5 := (v.gpr .x24).toNat
  f6 := (v.gpr .x25).toNat
  f7 := (v.gpr .x26).toNat
  f8 := sl 0
  f9 := sl 1
  f10 := sl 9
  f11 := 0
  bp := 0
  v0 := (v.v .v0).toNat
  v1 := (v.v .v1).toNat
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
/-- What Go needs of the registers when a function returns: the stack pointer, `g`, the frame pointer and the return address are as they were. -/
def Kept (v t : State) : Prop := t.sp = v.sp ∧ t.gpr .x28 = v.gpr .x28 ∧ t.gpr .x29 = v.gpr .x29 ∧ t.gpr .x30 = v.gpr .x30
/-- **A run of the proof's machine is one of Verified Garbage's**, that starts with the arguments and the regions of `W` in memory. -/
theorem run_vg {Lab : Type} {code : Lab → List (Ln Lab)} (all : Whole (multi L) ctrans code) {l : Lab} {Q : St → Prop} {v : State}
    (hP : v.sp.toNat + L.sp = P) (X : Fixed W L P v.rd v.wr)
    (args : ∀ i, i < L.args → (v.mem.read (BitVec.ofNat 64 (P + 8 * i)) 8).toNat = W.arg i)
    (r : ∀ s : St, s.mem = (fun _ => flat v.mem) → Run code W Q (code l) s)
    (gl : ∀ x, L.glob = some x → (v.syms x).toNat = W.base .k9 := by intro x h; cases h) :
    VRun vexec eval (vcode L code) (fun t => ∃ u, Q u ∧ (∃ sl, MRel W L P v.mem t.mem u.mem u.rt sl) ∧ Kept v t) (vcode L code l) v := by
  have h : Rel W L P v v (absSt v (v.mem.read (BitVec.ofNat 64 (P + 8 * L.args)) L.res).toNat fun i => (v.mem.read (BitVec.ofNat 64 (P - L.sp + L.low + 8 * i)) 8).toNat) :=
    ⟨fun {r q} hr => by cases r <;> cases hr <;> rfl, fun {r q} hr => by cases r <;> cases hr <;> rfl, by
      have m := MRel.start (P := P) args
      refine slots_of (f := fun i => (v.mem.read (BitVec.ofNat 64 (P - L.sp + L.low + 8 * i)) 8).toNat) ⟨fun k a h1 h2 => ?_, m.arg, m.rt, m.same, m.frm⟩ ⟨rfl, rfl, rfl⟩
      refine Eq.trans ?_ (m.bytes k a h1 h2); cases k <;> rfl, no, no, no, no, gl, hP, ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩
  refine (Run.link (R := Rel W L P v) (fun h o t => sims X h o t) (fun h e t => bsim h e t) all
    (r _ (funext fun k => by cases k <;> rfl)) h (all _)).mono fun t ⟨u, q, g⟩ => ⟨u, q, ⟨_, g.mr⟩, g.k.2.2.1, ?_, ?_, ?_⟩ <;>
  exact g.k.2.2.2 _ (fun r => by cases r <;> decide) (by decide)
end Zstd.ARM64
