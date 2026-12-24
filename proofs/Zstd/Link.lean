import Zstd.Tac
import VerifiedGarbage.TCB.Mem
/-! What the links to Verified Garbage's two machines share: the rules for jumps, which are trusted, and how the regions of
`Zstd.Machine` lie in its memory. -/
namespace Zstd.Asm
open VG (Mem Addr Region InRegions)

/-! ### Trusted: how code runs -/
/-- A line of code whose instructions are `J` and whose conditions are `C`. -/
inductive Vn (J C Lab : Type) | i (x : J) | jcc (c : C) (l : Lab) | jmp (l : Lab) | ret
/-- A finite run to `RET`, without a fault, to a state in `Q`. `step` and `cond` are the machine's: `none` is a fault. -/
inductive VRun {S J C Lab : Type} (step : J → S → Option S) (cond : C → S → Option Bool) (code : Lab → List (Vn J C Lab))
    (Q : S → Prop) : List (Vn J C Lab) → S → Prop
  | ret {s c} : Q s → VRun step cond code Q (.ret :: c) s
  | i {s s' x c} : step x s = some s' → VRun step cond code Q c s' → VRun step cond code Q (.i x :: c) s
  | jmp {s l c} : VRun step cond code Q (code l) s → VRun step cond code Q (.jmp l :: c) s
  | taken {s k l c} : cond k s = some true → VRun step cond code Q (code l) s → VRun step cond code Q (.jcc k l :: c) s
  | not {s k l c} : cond k s = some false → VRun step cond code Q c s → VRun step cond code Q (.jcc k l :: c) s

/-- The instructions `js` in a row. -/
def many {S J : Type} (step : J → S → Option S) : List J → S → Option S
  | [], s => some s
  | j :: js, s => (step j s).bind (many step js)

/-! ### A run of the proof's machine is one of theirs -/
/-- A line in the instructions of an architecture. Go's assembler makes several of some steps, such as a load of a large constant. -/
def Ln.tr {J C Lab : Type} (tI : I → Option (List J)) (tC : Cond → Option C) : Ln Lab → Option (List (Vn J C Lab))
  | .i x => (tI x).map (·.map .i) | .jcc c l => (tC c).map ([.jcc · l]) | .jmp l => some [.jmp l] | .ret => some [.ret]
/-- Lines in the instructions of an architecture. A line without a translation is left out; `Whole` says that there is none. -/
def trs {J C Lab : Type} (tI : I → Option (List J)) (tC : Cond → Option C) (c : List (Ln Lab)) : List (Vn J C Lab) :=
  c.flatMap fun x => (x.tr tI tC).getD []
def Whole {J C Lab : Type} (tI : I → Option (List J)) (tC : Cond → Option C) (code : Lab → List (Ln Lab)) : Prop :=
  ∀ l, ((code l).all fun x => (x.tr tI tC).isSome) = true

theorem VRun.many {S J C Lab : Type} {step : J → S → Option S} {cond : C → S → Option Bool} {code : Lab → List (Vn J C Lab)} {Q : S → Prop}
    {c : List (Vn J C Lab)} {s' : S} : ∀ {js : List J} {s : S}, Asm.many step js s = some s' → VRun step cond code Q c s' →
      VRun step cond code Q (js.map .i ++ c) s
  | [], s, h, r => by cases h; exact r
  | j :: js, s, h, r => by
    simp only [Asm.many, Option.bind_eq_some_iff] at h
    obtain ⟨t, h1, h2⟩ := h
    exact .i h1 (VRun.many h2 r)
theorem Run.link {S J C Lab : Type} {step : J → S → Option S} {cond : C → S → Option Bool} {tI : I → Option (List J)} {tC : Cond → Option C}
    {W : World} {Q : St → Prop} {R : S → St → Prop}
    (hi : ∀ {v s i js}, R v s → ok W s i → tI i = some js → ∃ v', many step js v = some v' ∧ R v' (next W s i))
    (hc : ∀ {v s k c b}, R v s → holds s k = some b → tC k = some c → cond c v = some b)
    {code : Lab → List (Ln Lab)} (all : Whole tI tC code) {c s} (r : Run code W Q c s) :
    ∀ {v}, R v s → (c.all fun x => (x.tr tI tC).isSome) = true →
      VRun step cond (fun l => trs tI tC (code l)) (fun v' => ∃ s', Q s' ∧ R v' s') (trs tI tC c) v := by
  induction r with
  | ret q => intro v h _; exact .ret ⟨_, q, h⟩
  | @i s x c o _ ih =>
    intro v h a
    simp only [List.all_cons, Bool.and_eq_true] at a
    obtain ⟨a, b⟩ := a
    cases t : tI x with
    | none => simp [Ln.tr, t] at a
    | some js =>
      obtain ⟨v', e, h'⟩ := hi h o t
      rw [trs, List.flatMap_cons, show (Ln.tr tI tC (.i x : Ln Lab)).getD [] = js.map .i by simp [Ln.tr, t]]
      exact .many e (ih h' b)
  | jmp _ ih => intro v h _; exact .jmp (ih h (all _))
  | @taken s k l c o _ ih =>
    intro v h a
    simp only [List.all_cons, Bool.and_eq_true] at a
    cases t : tC k with
    | none => simp [Ln.tr, t] at a
    | some j =>
      rw [trs, List.flatMap_cons, show (Ln.tr tI tC (.jcc k l)).getD [] = [.jcc j l] by simp [Ln.tr, t]]
      exact .taken (hc h o t) (ih h (all _))
  | @not s k l c o _ ih =>
    intro v h a
    simp only [List.all_cons, Bool.and_eq_true] at a
    obtain ⟨a, b⟩ := a
    cases t : tC k with
    | none => simp [Ln.tr, t] at a
    | some j =>
      rw [trs, List.flatMap_cons, show (Ln.tr tI tC (.jcc k l)).getD [] = [.jcc j l] by simp [Ln.tr, t]]
      exact .not (hc h o t) (ih h b)
theorem VRun.mono {S J C Lab : Type} {step : J → S → Option S} {cond : C → S → Option Bool} {code : Lab → List (Vn J C Lab)}
    {P P' : S → Prop} (hp : ∀ t, P t → P' t) {c s} (h : VRun step cond code P c s) : VRun step cond code P' c s := by
  induction h with
  | ret h => exact .ret (hp _ h)
  | i o _ ih => exact .i o ih
  | jmp _ ih => exact .jmp ih
  | taken o _ ih => exact .taken o ih
  | not o _ ih => exact .not o ih

/-! ### Registers -/
theorem get_set (s : St) (d r : R) (n : Nat) : (s.set d n).get r = if r = d then n else s.get r := by cases d <;> cases r <;> rfl
theorem set_fl {s : St} {d n z c l} : (s.set d n).fl z c l = (s.fl z c l).set d n := by cases d <;> rfl
theorem set_fls {s : St} {d n z c l g} : (s.set d n).fls z c l g = (s.fls z c l g).set d n := by cases d <;> rfl
/-- A new register changes nothing else. -/
theorem set_same (s : St) (d : R) (v : Nat) : (s.set d v).mem = s.mem ∧ (s.set d v).rt = s.rt ∧ (s.set d v).zf = s.zf ∧ (s.set d v).cf = s.cf ∧
    (s.set d v).lf = s.lf ∧ (s.set d v).sf = s.sf := by cases d <;> exact ⟨funext fun k => by cases k <;> rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem setm_same (s : St) (k : K) (m : Nat → Byte) : (∀ r, (s.setm k m).get r = s.get r) ∧ (s.setm k m).rt = s.rt ∧ (s.setm k m).zf = s.zf ∧
    (s.setm k m).cf = s.cf ∧ (s.setm k m).lf = s.lf ∧ (s.setm k m).sf = s.sf ∧ (s.setm k m).mem = fun j => if j = k then m else s.mem j := by
  cases k <;> exact ⟨fun r => by cases r <;> rfl, rfl, rfl, rfl, rfl, rfl, funext fun j => by cases j <;> rfl⟩

/-! ### Bytes -/
/-- A byte of a read. -/
theorem read_byte (m : Mem) (a : Addr) {n j : Nat} (hj : j < n) :
    (m.read a n).extractLsb' (8 * j) 8 = m (a + BitVec.ofNat 64 j) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    simp only [Mem.read]
    cases j with
    | zero => ext i hi; simp [BitVec.getLsbD_append, hi]
    | succ j =>
      have : a + BitVec.ofNat 64 (j + 1) = a + 1 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; rw [Nat.add_comm, BitVec.ofNat_add]; rfl
      rw [this, ← ih (a + 1) (by omega)]
      ext i hi
      simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, show ¬ (8 * (j + 1) + i < 8) by omega, ite_false]
      congr 1; omega
/-- The bytes that a store of the low `w` bytes of a register writes. -/
theorem byteOf_low {w k j : Nat} {n : BitVec (8 * w)} (e : n.toNat = k % 2 ^ (8 * w)) (hj : j < w) : byteOf k j = n.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, e, byteOf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.pow_mul,
    show 2 ^ 8 = 256 from rfl]
  obtain ⟨d, rfl⟩ : ∃ d, w = j + (d + 1) := ⟨w - j - 1, by omega⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left ..)]
theorem read_le (m : Nat → Byte) (mem : Mem) (w : Nat) : ∀ (a : Addr) (n : Nat),
    (∀ j, j < w → m (n + j) = mem (a + BitVec.ofNat 64 j)) → (mem.read a w).toNat = le m n w := by
  induction w with
  | zero => intros; simp [Mem.read, le_zero]
  | succ w ih =>
    intro a n h
    have h0 := h 0 (by omega)
    have := ih (a + 1) (n + 1) fun j hj => by
      rw [show n + 1 + j = n + (j + 1) by omega, h _ (by omega)]; congr 1
      rw [BitVec.add_assoc]; congr 1; rw [Nat.add_comm, BitVec.ofNat_add]; rfl
    simp only [Nat.add_zero, BitVec.add_zero] at h0
    simp only [Mem.read, le_zero, le_succ, BitVec.toNat_append, this, h0]
    have := (mem a).isLt
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt this]; omega
theorem read_write (m : Mem) (a : Addr) {n : Nat} (hn : n ≤ 4096) (u : BitVec (8 * n)) : (m.write a n u).read a n = u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have q := read_byte (m.write a n u) a (show i / 8 < n by omega)
  have q2 : (m.write a n u) (a + BitVec.ofNat 64 (i / 8)) = u.extractLsb' (8 * (i / 8)) 8 := by
    have z : (a + BitVec.ofNat 64 (i / 8) - a).toNat = i / 8 := by bv_omega
    simp only [Mem.write, z]; rw [ite_eq_left (by omega)]
  have q3 := congrArg (·.getLsbD (i % 8)) (q.trans q2)
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at q3
  exact q3
/-- A read of `r` bytes elsewhere than a store. -/
theorem read_other {mem : Mem} {a : Addr} {w n r : Nat} {u : BitVec (8 * w)} (h : r = 0 ∨ n + r ≤ a.toNat ∨ a.toNat + w ≤ n) (hn : n + r < 18446744073709551616)
    (hw : a.toNat + w < 18446744073709551616) : (mem.write a w u).read (BitVec.ofNat 64 n) r = mem.read (BitVec.ofNat 64 n) r := by
  refine BitVec.eq_of_toNat_eq ?_
  refine (read_le (fun n => mem.write a w u (BitVec.ofNat 64 n)) _ r _ n fun j hj => ?_).trans
    ((le_congr fun j hj => ?_).trans (read_le (fun n => mem (BitVec.ofNat 64 n)) _ r _ n fun j hj => ?_).symm)
  · simp only [BitVec.ofNat_add]
  · simp only [Mem.write]; rw [ite_eq_right (by bv_omega)]
  · simp only [BitVec.ofNat_add]

set_option hygiene false in
/-- `t` says what an instruction is translated to: the registers and operands that it has, as `p`. -/
macro "untr" p:Lean.Parser.Tactic.rcasesPatMed : tactic => `(tactic| (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at t; obtain $p := t))

/-! ### Memory -/
/-- How a function finds its arguments: how many there are, of 8 bytes each, how many bytes the result behind them has, or 0, and how far below
them the stack pointer is. `slots` is how many words of 8 bytes the function has, and `low` how many bytes above the stack pointer they begin. -/
structure Lay where
  (args res sp slots : Nat)
  low : Nat := 0
  /-- The variable of Go's that the function names, if it has one. It is region `k9`. -/
  glob : Option String := none

/-- `n` bytes at `a` and `m` bytes at `b` do not overlap. -/
structure Apart (a n b m : Nat) : Prop where
  ne : n = 0 ∨ m = 0 ∨ a + n ≤ b ∨ b + m ≤ a
/-- Where everything is, which does not change in a run: the arguments at `P`, and the regions of `W`. `rd` and `wr` are what Verified
Garbage's machine lets the code read, and read and write. Addresses are below 2^48, as an operating system gives them to a program. -/
structure Fixed (W : World) (L : Lay) (P : Nat) (rd wr : List Region) : Prop where
  lay : L.args ≤ 16 ∧ L.res ≤ 8 ∧ L.slots ≤ 12 ∧ L.low + 8 * L.slots + 8 ≤ L.sp ∧ L.sp ≤ 4096 ∧ L.sp % 8 = 0
  low : L.sp ≤ P
  top : P + 8 * L.args + L.res < 281474976710656
  hi : ∀ k, W.base k + W.len k < 281474976710656
  reg : ∀ k, 0 < W.len k → ⟨BitVec.ofNat 64 (W.base k), W.len k⟩ ∈ if W.wr k then wr else rd
  arg : ⟨BitVec.ofNat 64 P, 8 * L.args⟩ ∈ rd
  ret : 0 < L.res → ⟨BitVec.ofNat 64 (P + 8 * L.args), L.res⟩ ∈ wr
  apart : ∀ k j, k ≠ j → W.wr k = true → Apart (W.base k) (W.len k) (W.base j) (W.len j)
  aret : ∀ k, Apart (W.base k) (W.len k) (P + 8 * L.args) L.res
  aarg : ∀ k, W.wr k = true → Apart (W.base k) (W.len k) P (8 * L.args)
  frame : 0 < L.slots → ⟨BitVec.ofNat 64 (P - L.sp + L.low), 8 * L.slots⟩ ∈ wr
  aframe : ∀ k, Apart (W.base k) (W.len k) (P - L.sp + L.low) (8 * L.slots)

/-- The regions `m`, the result `rt` and the slots `sl` describe `mem`, which differs from `mem0` only in the regions that may be written, in the
result, and in the slots. -/
structure MRel (W : World) (L : Lay) (P : Nat) (mem0 mem : Mem) (m : K → Nat → Byte) (rt : Nat) (sl : Nat → Nat) : Prop where
  bytes : ∀ k (a : Addr), W.base k ≤ a.toNat → a.toNat < W.base k + W.len k → m k a.toNat = mem a
  arg : ∀ i, i < L.args → (mem.read (BitVec.ofNat 64 (P + 8 * i)) 8).toNat = W.arg i
  rt : (mem.read (BitVec.ofNat 64 (P + 8 * L.args)) L.res).toNat = rt
  same : ∀ a : Addr, (∀ k, W.wr k = true → ¬ (W.base k ≤ a.toNat ∧ a.toNat < W.base k + W.len k)) →
    ¬ (P + 8 * L.args ≤ a.toNat ∧ a.toNat < P + 8 * L.args + L.res) → ¬ (P - L.sp + L.low ≤ a.toNat ∧ a.toNat < P - L.sp + L.low + 8 * L.slots) → mem a = mem0 a
  frm : ∀ i, i < L.slots → (mem.read (BitVec.ofNat 64 (P - L.sp + L.low + 8 * i)) 8).toNat = sl i

variable {W : World} {L : Lay} {P : Nat} {rd wr : List Region} {mem0 mem : Mem} {m : K → Nat → Byte} {rt : Nat} {sl : Nat → Nat}

/-- A load that the proof's machine allows. -/
theorem MRel.ld (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) {k : K} {a : Addr} {n w : Nat} (e : a.toNat = n) (o : Rd W k n w) (hw : 0 < w) :
    InRegions (rd ++ wr) a w ∧ (mem.read a w).toNat = le (m k) n w := by
  subst e
  have t := X.hi k; have r := X.reg k (by omega)
  refine ⟨⟨_, ?_, show Region.Contains ⟨BitVec.ofNat 64 (W.base k), W.len k⟩ a w by simp only [Region.Contains]; bv_omega⟩, read_le _ _ _ _ _ fun j hj => ?_⟩
  · split at r
    · exact List.mem_append_right _ r
    · exact List.mem_append_left _ r
  · have q : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by bv_omega
    rw [← h.bytes k _ (by omega) (by omega), q]
/-- A store that it allows. -/
theorem MRel.st (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) {k : K} {a : Addr} {n w : Nat} (e : a.toNat = n) (o : Rd W k n w ∧ W.wr k = true) (hw : 0 < w) :
    InRegions wr a w ∧ ∀ (u : BitVec (8 * w)) (f : Nat → Byte), (∀ j, j < w → f j = u.extractLsb' (8 * j) 8) →
      MRel W L P mem0 (mem.write a w u) (fun j => if j = k then put (m k) n w f else m j) rt sl := by
  subst e
  obtain ⟨⟨o1, o2⟩, o3⟩ := o
  have t := X.hi k; have r := X.reg k (by omega); have g := (X.aret k).ne; have g' := (X.aarg k o3).ne; have p := X.top; have g2 := (X.aframe k).ne; have la := X.lay; have lw := X.low
  rw [o3] at r
  refine ⟨⟨_, r, by simp only [Region.Contains]; bv_omega⟩, fun u f hf => ⟨fun j x h1 h2 => ?_, fun i hi => ?_, ?_, fun x h1 h2 h3 => ?_, fun i hi => ?_⟩⟩
  · simp only [Mem.write]
    by_cases c : j = k
    · subst c; rw [ite_eq_left rfl]; simp only [put]
      by_cases c : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + w
      · have q : (x - a).toNat = x.toNat - a.toNat := by bv_omega
        rw [ite_eq_left c, ite_eq_left (by omega), q]; exact hf _ (by omega)
      · rw [ite_eq_right c, ite_eq_right (by bv_omega)]; exact h.bytes j x h1 h2
    · have := (X.apart k j (Ne.symm c) o3).ne; have := X.hi j
      rw [ite_eq_right c, ite_eq_right (by bv_omega)]; exact h.bytes j x h1 h2
  · rw [← h.arg i hi, read_other (by omega) (by omega) (by omega)]
  · rw [← h.rt, read_other (by omega) (by omega) (by omega)]
  · simp only [Mem.write]; rw [ite_eq_right (by have := h1 k o3; bv_omega)]; exact h.same x h1 h2 h3
  · rw [← h.frm i hi, read_other (by omega) (by omega) (by omega)]
/-- A load of an argument. -/
theorem MRel.get (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) {i : Nat} (hi : i < L.args) {a : Addr} (e : a.toNat = P + 8 * i) :
    InRegions (rd ++ wr) a 8 ∧ (mem.read a 8).toNat = W.arg i := by
  have := X.top
  have ea : a = BitVec.ofNat 64 (P + 8 * i) := by bv_omega
  exact ⟨⟨_, List.mem_append_left _ X.arg, by simp only [Region.Contains]; bv_omega⟩, by rw [ea]; exact h.arg i hi⟩
/-- The store of the result, of `r` bytes. -/
theorem MRel.ret (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) {r : Nat} (q : L.res = r) (q0 : 0 < r) {a : Addr} (e : a.toNat = P + 8 * L.args)
    (u : BitVec (8 * r)) : InRegions wr a r ∧ MRel W L P mem0 (mem.write a r u) m u.toNat sl := by
  subst q
  have t := X.top; have la := X.lay; have lw := X.low
  have ea : a = BitVec.ofNat 64 (P + 8 * L.args) := by bv_omega
  refine ⟨⟨_, X.ret q0, by simp only [Region.Contains]; bv_omega⟩, fun j x h1 h2 => ?_, fun i hi => ?_, ?_, fun x h1 h2 h3 => ?_, fun i hi => ?_⟩
  · have := (X.aret j).ne; have := X.hi j
    simp only [Mem.write]; rw [ite_eq_right (by bv_omega)]; exact h.bytes j x h1 h2
  · rw [← h.arg i hi, read_other (by omega) (by omega) (by omega)]
  · rw [← ea]; exact congrArg _ (read_write _ _ (by omega) _)
  · simp only [Mem.write]; rw [ite_eq_right (by bv_omega)]; exact h.same x h1 h2 h3
  · rw [← h.frm i hi, read_other (by omega) (by omega) (by omega)]
/-- A load of a slot. -/
theorem MRel.lds (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) {i : Nat} (hi : i < L.slots) {a : Addr} (e : a.toNat = P - L.sp + L.low + 8 * i) :
    InRegions (rd ++ wr) a 8 ∧ (mem.read a 8).toNat = sl i := by
  have := X.top; have := X.lay; have := X.low
  have ea : a = BitVec.ofNat 64 (P - L.sp + L.low + 8 * i) := by bv_omega
  exact ⟨⟨_, List.mem_append_right _ (X.frame (by omega)), by simp only [Region.Contains]; bv_omega⟩, by rw [ea]; exact h.frm i hi⟩
/-- A store to a slot. -/
theorem MRel.sts (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) {i : Nat} (hi : i < L.slots) {a : Addr} (e : a.toNat = P - L.sp + L.low + 8 * i) (u : BitVec 64) :
    InRegions wr a 8 ∧ MRel W L P mem0 (mem.write a 8 u) m rt (fun j => if j = i then u.toNat else sl j) := by
  have t := X.top; have la := X.lay; have lw := X.low
  have ea : a = BitVec.ofNat 64 (P - L.sp + L.low + 8 * i) := by bv_omega
  refine ⟨⟨_, X.frame (by omega), by simp only [Region.Contains]; bv_omega⟩, fun j x h1 h2 => ?_, fun i hi => ?_, ?_, fun x h1 h2 h3 => ?_, fun j hj => ?_⟩
  · have := (X.aframe j).ne; have := X.hi j
    simp only [Mem.write]; rw [ite_eq_right (by bv_omega)]; exact h.bytes j x h1 h2
  · rw [← h.arg i hi, read_other (by omega) (by omega) (by omega)]
  · rw [← h.rt, read_other (by omega) (by omega) (by omega)]
  · simp only [Mem.write]; rw [ite_eq_right (by bv_omega)]; exact h.same x h1 h2 h3
  · by_cases c : j = i
    · subst c; rw [ite_eq_left rfl, ← ea]; exact congrArg _ (read_write (n := 8) _ _ (by omega) _)
    · rw [ite_eq_right c, ← h.frm j hj, read_other (by omega) (by omega) (by omega)]

/-- The regions of the proof's machine at the start: they are all the same memory. -/
def flat (mem : Mem) (n : Nat) : Byte := mem (BitVec.ofNat 64 n)
theorem MRel.start (X : ∀ i, i < L.args → (mem.read (BitVec.ofNat 64 (P + 8 * i)) 8).toNat = W.arg i) :
    MRel W L P mem mem (fun _ => flat mem) (mem.read (BitVec.ofNat 64 (P + 8 * L.args)) L.res).toNat
      (fun i => (mem.read (BitVec.ofNat 64 (P - L.sp + L.low + 8 * i)) 8).toNat) :=
  ⟨fun _ a _ _ => by simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq], X, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-! ### What a contract says, as numbers -/
theorem flat_read (mem : Mem) (a : Addr) (w : Nat) : (mem.read a w).toNat = le (flat mem) a.toNat w :=
  read_le _ _ _ _ _ fun j _ => by simp only [flat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem flat64 (mem : Mem) (a : Addr) : (mem.readW a 64).toNat = le (flat mem) a.toNat 8 := by
  rw [← flat_read]; simp only [Mem.readW, BitVec.setWidth_eq]
theorem flat16 (mem : Mem) (a : Addr) : (mem.readW a 16).toNat = le (flat mem) a.toNat 2 := by
  rw [← flat_read]; simp only [Mem.readW, BitVec.setWidth_eq]
theorem flat8 (mem : Mem) (a : Addr) : (mem a).toNat = le (flat mem) a.toNat 1 := by
  rw [le_one]; simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem disj {a b : Addr} {n m : Nat} (h : Region.Disjoint ⟨a, n⟩ ⟨b, m⟩) : Apart a.toNat n b.toNat m := by
  refine ⟨Classical.byContradiction fun c => ?_⟩
  simp only [not_or] at c
  by_cases d : a.toNat ≤ b.toNat
  · exact h b (by simp only [Region.Contains]; bv_omega) (by simp only [Region.Contains]; bv_omega)
  · exact h a (by simp only [Region.Contains]; bv_omega) (by simp only [Region.Contains]; bv_omega)
theorem disj' {a n b m : Nat} (h : Apart a n b m) : Apart b m a n := ⟨by have := h.ne; omega⟩

/-! ### Bits -/
theorem get_fls {s : St} {z c l n} {r : R} : (s.fls z c l n).get r = s.get r := by cases r <;> rfl
theorem setm_fls {s : St} {k m z c l n} : (s.setm k m).fls z c l n = (s.fls z c l n).setm k m := by cases k <;> rfl
theorem msb_neg (x : BitVec 64) : x.msb = isNeg x.toNat := by rw [BitVec.msb_eq_decide, isNeg]
theorem sub_toNat {a b : BitVec 64} : (a - b).toNat = (((a.toNat : Int) - b.toNat) % W64).toNat := by
  rw [BitVec.toNat_sub]; have := a.isLt; have := b.isLt; omega
/-- A new low byte. -/
theorem low8 (x : BitVec 64) (b : BitVec 8) : ((x >>> 8) <<< 8 ||| b.setWidth 64).toNat = x.toNat / 256 * 256 + b.toNat := by
  have h := x.isLt; have hb := b.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x.toNat / 2 ^ 8 * 2 ^ 8 < 2 ^ 64 by omega),
    show x.toNat / 2 ^ 8 * 2 ^ 8 = 2 ^ 8 * (x.toNat / 2 ^ 8) from Nat.mul_comm .., ← Nat.two_pow_add_eq_or_of_lt hb]
/-- Bits `k` to `k + w - 1`. -/
theorem field (x : BitVec 64) (k w : Nat) : ((x >>> k).setWidth w |>.setWidth 64).toNat = x.toNat / 2 ^ k % 2 ^ w := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt))
/-- 8 bytes, as the machines have them. -/
theorem word8 {mem : Mem} {a : Addr} {n : Nat} (h : (mem.read a 8).toNat = n) : (mem.readW a 64).toNat = n := by
  simp only [Mem.readW, BitVec.setWidth_eq]; exact h
theorem rol_link (x : BitVec 64) (k : Nat) : (x.rotateLeft k).toNat = rol x.toNat k := by rw [rol, BitVec.ofNat_toNat, BitVec.setWidth_eq]
/-- Arm moves the bits down in a circle. -/
theorem ror_link (x : BitVec 64) {k : Nat} (h : 1 ≤ k ∧ k < 64) : (x.rotateRight (64 - k)).toNat = rol x.toNat k := by
  rw [← rol_link, BitVec.toNat_rotateLeft, BitVec.toNat_rotateRight, Nat.mod_eq_of_lt (show 64 - k < 64 by omega), Nat.mod_eq_of_lt h.2, show 64 - (64 - k) = k by omega, Nat.or_comm]
theorem clz_link (x : BitVec 64) : x.clz.toNat = clz x.toNat := by
  rw [BitVec.toNat_clz, clz]
  by_cases c : x = 0
  · subst c; rfl
  · have : ¬ x.toNat = 0 := fun e => c (BitVec.eq_of_toNat_eq e)
    simp only [c, this, ite_false]; omega
theorem ctz_link (x : BitVec 64) : x.ctz.toNat = ctz x.toNat := by rw [ctz, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem bsr_link {x : BitVec 64} (h : x ≠ 0) : (63 - x.clz).toNat = x.toNat.log2 := by
  have b := (Nat.log2_lt (fun e => h (BitVec.eq_of_toNat_eq e))).mpr x.isLt
  have c : x.clz.toNat = 63 - x.toNat.log2 := by rw [BitVec.toNat_clz]; simp only [h, ite_false]; omega
  rw [BitVec.toNat_sub, c]; show (2 ^ 64 - (63 - x.toNat.log2) + 63) % 2 ^ 64 = _; omega
theorem sx16_link (x : BitVec 16) : (x.signExtend 64).toNat = sx16 x.toNat := by
  have := x.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide, sx16]
  by_cases c : x.toNat < 32768
  · rw [ite_eq_left c, ite_eq_right (by simp; omega)]; omega
  · rw [ite_eq_right c, ite_eq_left (by simp; omega)]; omega
end Zstd.Asm
