import encgo.pick
import Bridge.Context
/-! zstd's `chooseComp` never takes a table that lacks a code of the block. The estimate for such a table is 2^32 - 1, and all others stay far below it, also with what is added to them. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Bridge.Writing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
variable {d e f : fseEncoder} {x : Slice UInt32} {a b h n m : UInt32} {t : UInt8} {n' : Int64}

/-- What `approxSize` says of a table, also when its log is added. -/
def Est (a : UInt32) (d : fseEncoder) (x : Slice UInt32) : Prop := a.toNat = 4294967295 ∨ a.toNat < 33554432 ∧ covers d x
theorem conv_byte (t : UInt8) : (conv t : UInt32).toNat = t.toNat := conv8_32 t
theorem est_add (h : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers d x) (g : ¬ a = 4294967295) : Est (a + conv t) d x := by
  have c := conv_byte t
  have := t.toNat_lt
  rcases h with h | h
  · exact absurd (UInt32.toNat_inj.1 (show a.toNat = 4294967295 by omega)) g
  · refine Or.inr ⟨?_, h.2⟩
    rw [UInt32.toNat_add, c]; omega
/-- One that is not more than a small number can be used. -/
theorem Est.small (h : Est a d x) (g : a ≤ b) (s : b.toNat < 67108864) : covers d x := by
  have := UInt32.le_iff_toNat_le.1 g
  rcases h with h | h
  · omega
  · exact h.2
theorem min_left (g : min a b ≤ n) (l : a ≤ b) : a ≤ n := by
  rw [UInt32.le_iff_toNat_le] at *
  have : (min a b).toNat = min a.toNat b.toNat := by rw [UInt32.min_def]; split <;> simp_all [UInt32.le_iff_toNat_le] <;> omega
  omega
theorem min_right (g : min a b ≤ n) (l : ¬ a ≤ b) : b ≤ n := by
  rw [UInt32.le_iff_toNat_le] at *
  have : (min a b).toNat = min a.toNat b.toNat := by rw [UInt32.min_def]; split <;> simp_all [UInt32.le_iff_toNat_le] <;> omega
  omega
/-- The size of the new table, `a` for the codes and `h` for its description: if `a` is 2^32 - 1, the sum starts again at 0. -/
theorem size_new (s : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers d x) (h1 : (h.toNat : Int) ≤ 512) (h2 : 8 ≤ (h.toNat : Int)) : (a + h + ((a + h + 256) >>> 4)).toNat < 33554432 := by
  have q : (a + h).toNat < 16777216 + 512 := by rw [UInt32.toNat_add]; omega
  generalize a + h = s at *
  have p : (s.toNat + 256) % 2 ^ 32 = s.toNat + 256 := Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_add, UInt32.toNat_shiftRight, UInt32.toNat_add]
  show (s.toNat + ((s.toNat + 256) % 2 ^ 32) >>> 4) % 2 ^ 32 < _
  rw [p, Nat.shiftRight_eq_div_pow]; rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem size_exact {l : Int64} (s : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers d x) (h1 : 1 ≤ l.toInt) (h2 : l.toInt ≤ 64) : (a + (conv l : UInt32) * 8).toNat < 33554432 := by
  have c := conv_count (x := l) (by omega) (by omega)
  rw [UInt32.toNat_add, UInt32.toNat_mul, c]
  show (_ + _ * 8 % 2 ^ 32) % 2 ^ 32 < _
  omega
theorem size_log (s : a.toNat < 33554432) : (a + conv t).toNat < 33554432 + 256 := by
  have c := conv_byte t
  have := t.toNat_lt
  rw [UInt32.toNat_add, c]; omega
theorem size_margin (s : a.toNat < 33554432 + 256) (g : (b.toNat : Int) < 524288) : (a + b).toNat < 67108864 := by rw [UInt32.toNat_add]; omega

/-! ### The new table and its description -/
theorem valid_done (l5 : 5 ≤ d.actualTableLog.toNat) (l9 : d.actualTableLog.toNat ≤ 9) (z : d.norm.data.size = 256) (h : d.symbolLen.toNat ≤ 53) (s : Done d.count d.symbolLen d.actualTableLog d.norm) :
    Zstd.Fse.Valid d.actualTableLog.toNat (pl d.norm d.symbolLen) := by
  have hl : (pl d.norm d.symbolLen).length = d.symbolLen.toNat := by simp [pl]; omega
  have at' (j : Nat) (hj : j < d.symbolLen.toNat) : (pl d.norm d.symbolLen).getD j 0 = pb d.norm j := by
    simp [pl, pb, List.getD_eq_getElem?_getD, hj, show j < d.norm.data.size by omega]
  refine Shared.valid (f := ct d.count) ?_ ⟨l5, l9⟩
  rw [hl]
  refine ⟨fun j hj => by dsimp only; rw [at' j hj]; exact s.1 j hj, ?_⟩
  rw [← s.2]; exact upto_congr fun j hj => by dsimp only; rw [at' j hj]
theorem describable_of (l5 : 5 ≤ (d.actualTableLog.toNat : Int)) (l9 : (d.actualTableLog.toNat : Int) ≤ 9) (z : d.norm.data.size = 256) (h1 : 1 ≤ d.symbolLen.toNat) (h : d.symbolLen.toNat ≤ 53)
    (s : Done d.count d.symbolLen d.actualTableLog d.norm) (g : topped d) : describable d := by
  refine ⟨z, h1, h, valid_done (by omega) (by omega) z h s, ?_⟩
  have hl : (pl d.norm d.symbolLen).length = d.symbolLen.toNat := by simp [pl]; omega
  have e : (pl d.norm d.symbolLen).getLast?.getD 0 = pb d.norm (d.symbolLen.toNat - 1) := by
    rw [List.getLast?_eq_getElem?, hl]
    simp [pl, pb, show d.symbolLen.toNat - 1 < d.symbolLen.toNat by omega, show d.symbolLen.toNat - 1 < d.norm.data.size by omega]
  rw [e]
  intro q
  refine g (UInt32.toNat_inj.1 ?_)
  exact (s.1 (d.symbolLen.toNat - 1) (by omega)).1.1 q
/-- The description has at least one byte and at most 64. -/
theorem headed_size {old out : Slice UInt8} (h : headed d old out) (z : (old.data.size : Int) = 0) (r : ¬ d.useRLE = true) (p : ¬ d.preDefined = true) (u : ¬ d.reUsed = true) (l9 : (d.actualTableLog.toNat : Int) ≤ 9)
    (hl : d.symbolLen.toNat ≤ 53) : 1 ≤ out.len.toInt ∧ out.len.toInt ≤ 64 := by
  unfold headed at h
  rw [ite_eq_right r, ite_eq_right (by simp [p, u])] at h
  obtain ⟨l, e, ⟨-, bs, -, -, k⟩, s⟩ := h
  have q := congrArg List.length e
  have m : d.symbolLen.toNat * d.actualTableLog.toNat ≤ 53 * 9 := Nat.mul_le_mul hl (by omega)
  simp [nb] at q
  have := Slice.toInt_len out
  simp only [Slice.size] at *
  omega

/-! ### The histogram is that of `cur` -/
theorem knows_of (h : covers d x) (t : tells e.count e.symbolLen x) (c : f.count = e.count) (l : f.symbolLen = e.symbolLen) : knows d f := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨t1, t2⟩ := t
  refine ⟨h1, by rw [l, ← t1]; exact h2, fun k hk g => h3 k (by rw [t1, ← l]; exact hk) ?_⟩
  rw [t2 k (by rw [t1, ← l]; exact hk), ← c]; exact g

/-! ### A block with one code -/
theorem upto_two {f : Nat → Nat} {n i j : Nat} (hi : i < n) (hj : j < n) (h : i ≠ j) : f i + f j ≤ upto f n := by
  have a := upto_update (f := f) (g := fun k => if k = i then 0 else f k) hi fun k hk => (ite_eq_right hk).symm
  have b := upto_single (f := fun k => if k = i then 0 else f k) hj
  rw [ite_eq_left rfl] at a; rw [ite_eq_right (Ne.symm h)] at b; omega
/-- If the largest count is that of all sequences, the code that is there is the only one. -/
theorem only_of {v : UInt8} (h : histogram d d.maxCount) (p : peaked d) (c : counts d v) (r : remade d e) : only e v := by
  have ec : e.count = d.count := (have c := congrArg fseEncoder.count r.1; c)
  have el : e.symbolLen = d.symbolLen := (have c := congrArg fseEncoder.symbolLen r.1; c)
  obtain ⟨-, -, -, -, -, -, s⟩ := h
  obtain ⟨-, i, hi, p⟩ := p
  have z {j : Nat} (hj : j < d.symbolLen.toNat) (q : d.count.data[j]! ≠ 0) : j = i := Classical.byContradiction fun g => by
    have := upto_two (f := ct d.count) hi hj (Ne.symm g)
    have : (d.count.data[j]!).toNat ≠ 0 := fun t => q (UInt32.toNat_inj.1 t)
    dsimp only [ct] at *; omega
  unfold only counts; rw [ec, el]
  exact ⟨c, fun k hk q => (z hk q).trans (z c.1 c.2).symm⟩

/-! ### What the conditions need -/
/-- What `vcgen` says where the two ways to a sum with the table log meet. -/
theorem Est.join {s : UInt32} (j : (¬ a = 4294967295 ∧ ∃ f : fseEncoder, d = f ∧ s = a + conv f.actualTableLog) ∨ a = 4294967295 ∧ s = a) (h : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers d x) : Est s d x := by
  rcases j with ⟨g, f, rfl, rfl⟩ | ⟨g, rfl⟩
  · exact est_add h g
  · exact .inl (by rw [g]; rfl)
variable {s u v' w : UInt32} {l : UInt8} {k : Bool} {hdr : Slice UInt8} {p : fseEncoder}
/-- The predefined table is taken before a new one is made. -/
theorem knows_pre (j : (¬ a = 4294967295 ∧ ∃ f : fseEncoder, d = f ∧ s = a + conv f.actualTableLog) ∨ a = 4294967295 ∧ s = a) (h : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers d x)
    (g : min s u ≤ w) (q : s ≤ u) (r : (w.toNat : Int) < 33554432) (t : tells e.count e.symbolLen x) (c : f.count = e.count) (l : f.symbolLen = e.symbolLen) : knows d f :=
  knows_of ((Est.join j h).small (min_left g q) (by omega)) t c l
/-- And the previous one. -/
theorem knows_prev (j : (¬ a = 4294967295 ∧ ∃ f : fseEncoder, d = f ∧ u = a + conv f.actualTableLog) ∨ a = 4294967295 ∧ u = a) (h : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers d x)
    (g : min s u ≤ w) (q : ¬ s ≤ u) (r : (w.toNat : Int) < 33554432) (t : tells e.count e.symbolLen x) (c : f.count = e.count) (l : f.symbolLen = e.symbolLen) : knows d f :=
  knows_of ((Est.join j h).small (min_right g q) (by omega)) t c l
/-- One is taken after a new one was made, as it is not larger. -/
theorem knows_new (j : (¬ a = 4294967295 ∧ ∃ f : fseEncoder, d = f ∧ s = a + conv f.actualTableLog) ∨ a = 4294967295 ∧ s = a) (h : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers d x)
    (g : s ≤ w) (r : w.toNat < 67108864) (t : tells e.count e.symbolLen x) (c : f.count = e.count) (l : f.symbolLen = e.symbolLen) : knows d f :=
  knows_of ((Est.join j h).small g r) t c l
theorem remade_new (h : normalized { d with useRLE := false } e) : remade d e := by
  obtain ⟨h, z⟩ := h
  refine ⟨?_, z⟩
  rw [show e.rleVal = d.rleVal from (have c := congrArg fseEncoder.rleVal h; c)]; exact h
theorem remade_same (h : histogram d n') : remade d { d with useRLE := false } := ⟨rfl, h.1⟩
theorem histogram_of (h : histogram d n') : histogram { d with useRLE := false } n' := h
theorem hist_facts (h : histogram d n') : (d.count.data.size : Int) = 256 ∧ (d.symbolLen.toNat : Int) ≤ 53 ∧ 1 ≤ (d.symbolLen.toNat : Int) ∧ (d.norm.data.size : Int) = 256 := by
  obtain ⟨a, b, c, d, -⟩ := h; omega
theorem same_count (h : remade d e) : e.maxCount.toInt = d.maxCount.toInt := by rw [show e.maxCount = d.maxCount from (have c := congrArg fseEncoder.maxCount h.1; c)]
/-- What holds of the encoder with its new table. -/
theorem made_new {n' : Int64} (h : normalized { d with useRLE := false } e) (u : ¬ d.maxCount = n') (r : e.useRLE = true ↔ (e.maxCount.toInt : Int) = n'.toInt) (p : ¬ d.preDefined = true) (q : ¬ d.reUsed = true) :
    ¬ e.useRLE = true ∧ ¬ e.preDefined = true ∧ ¬ e.reUsed = true ∧ e.count = d.count ∧ e.symbolLen = d.symbolLen ∧ (e.norm.data.size : Int) = 256 := by
  obtain ⟨h, z⟩ := h
  have c : e.maxCount = d.maxCount := (have c := congrArg fseEncoder.maxCount h; c)
  refine ⟨fun g => u (Int64.toInt_inj.1 (by rw [← c]; exact r.1 g)), ?_, ?_, (have c := congrArg fseEncoder.count h; c), (have c := congrArg fseEncoder.symbolLen h; c), by omega⟩
  · rw [show e.preDefined = d.preDefined from (have c := congrArg fseEncoder.preDefined h; c)]; exact p
  · rw [show e.reUsed = d.reUsed from (have c := congrArg fseEncoder.reUsed h; c)]; exact q
theorem log_max {y m : UInt8} (j : (!k) = true ∧ y = 8 ∨ ¬ (!k) = true ∧ y = m) (g : 8 ≤ (m.toNat : Int)) : 8 ≤ (y.toNat : Int) ∧ (y.toNat : Int) ≤ m.toNat := by
  rcases j with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨by decide, g⟩
  · exact ⟨g, Int.le_refl _⟩
theorem max_new {n' : Int64} (h : normalized { d with useRLE := false } e) (u : ¬ d.maxCount = n') : ¬ e.maxCount.toInt = n'.toInt := by
  have c := congrArg fseEncoder.maxCount h.1
  exact fun g => u (by rw [← show e.maxCount = d.maxCount from c]; exact Int64.toInt_inj.1 g)
theorem topped_of (h : topped d) (c : e.count = d.count) (l : e.symbolLen = d.symbolLen) : topped e := by unfold topped; rw [c, l]; exact h
theorem describable_new {q r : Prop} {y : Int} (l5 : 5 ≤ (e.actualTableLog.toNat : Int)) (l9 : (e.actualTableLog.toNat : Int) ≤ y) (y9 : y ≤ 9) (z : (e.norm.data.size : Int) = 256) (h1 : 1 ≤ (d.symbolLen.toNat : Int)) (h : (d.symbolLen.toNat : Int) ≤ 53)
    (i : ¬ e.useRLE = true → (shared e ∧ q) ∧ r) (g : ¬ e.useRLE = true) (o : topped d) (c : e.count = d.count) (l : e.symbolLen = d.symbolLen) : describable e :=
  describable_of l5 (by omega) (by omega) (by rw [l]; omega) (by rw [l]; omega) (i g).1.1 (topped_of o c l)
theorem tables_of (i : ¬ e.useRLE = true → (shared e ∧ sized e) ∧ encodes e) (g : ¬ e.useRLE = true) : (shared e ∧ sized e) ∧ encodes e := i g
theorem len_new (l : e.symbolLen = d.symbolLen) (h : (d.symbolLen.toNat : Int) ≤ 53) : (e.symbolLen.toNat : Int) ≤ 53 := by rw [l]; exact h
theorem usable_new (i : ¬ e.useRLE = true → (shared e ∧ sized e) ∧ encodes e) (g : ¬ e.useRLE = true) (z : (e.norm.data.size : Int) = 256) : usable e := ⟨by omega, .inr (.inr (i g).1.2.2.2)⟩
theorem single_log {v : UInt8} (h : single d v) : (d.actualTableLog.toNat : Int) ≤ 9 := by rw [h.2.2.1]; decide
/-- `nSizePrev`, which has the size of the description itself if one was written. -/
theorem prev_small {N : Bool} (j : (k = true ∧ ∃ (o1 : Slice UInt8) (o2 : Option Err), equal e e ∧ headed e hdr o1 ∧ ((N = true ∧ ∃ b : UInt32, ((b.toNat : Int) = 4294967295 ∨ (b.toNat : Int) < 16777216 ∧ covers e x) ∧ u = b + conv o1.len * 8) ∨ ¬ N = true ∧ u = a + h + (a + h + 256) >>> 4)) ∨ ¬ k = true ∧ u = a + h + (a + h + 256) >>> 4)
    (S : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers e x) (h1 : (h.toNat : Int) ≤ 512) (h2 : ¬ e.preDefined = true → 8 ≤ (h.toNat : Int)) (z : (hdr.data.size : Int) = 0) (r : ¬ e.useRLE = true) (p : ¬ e.preDefined = true) (q : ¬ e.reUsed = true)
    (l9 : (e.actualTableLog.toNat : Int) ≤ 9) (l : (e.symbolLen.toNat : Int) ≤ 53) : u.toNat < 33554432 := by
  have b := size_new S h1 (h2 p)
  rcases j with ⟨-, o1, -, -, H, ⟨-, c, C, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩
  · have g := headed_size H z r p q l9 (by omega); exact size_exact C g.1 g.2
  · exact b
  · exact b
theorem size_small' (j : k = true ∧ s = u ∨ ¬ k = true ∧ s = a + h + (a + h + 256) >>> 4) (U : u.toNat < 33554432) (S : (a.toNat : Int) = 4294967295 ∨ (a.toNat : Int) < 16777216 ∧ covers e x) (h1 : (h.toNat : Int) ≤ 512) (h2 : ¬ e.preDefined = true → 8 ≤ (h.toNat : Int)) (p : ¬ e.preDefined = true) : s.toNat < 33554432 := by
  rcases j with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact U
  · exact size_new S h1 (h2 p)
open Lean Meta Elab Tactic in
/-- Closes the condition if the context says that a number is another one, as for a way to choose a table that is not the one it speaks of. -/
elab "z_mode" : tactic => liftMetaTactic fun g => g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 && !ty.hasFVar && !ty.hasMVar then
      if (← whnfD (← mkDecide (mkNot ty))).isConstOf ``Bool.true then
        g.assign (← mkFalseElim (← g.getType) (mkApp (← mkDecideProof (mkNot ty)) d.toExpr))
        return []
  return [g]

set_option Elab.async false
set_option maxErrors 1000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem blockEnc.chooseComp.correct : blockEnc.chooseComp.spec := by
  intro b n hdr cur prev std k m
  -- With `+jp`, `vcgen` of Lean 4.37 makes a wrong proof if it has to find out that a pointer is not nil.
  rcases b with _ | b
  · exact of_false (by simp)
  rcases cur with _ | cur
  · exact of_false (by simp)
  rcases prev with _ | prev
  · exact of_false (by simp)
  rcases std with _ | std
  · exact of_false (by simp)
  vcgen +jp [blockEnc.chooseComp]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals (try z_some)
    all_goals z_ptr
    all_goals z_mode
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals (try have H := hist_facts a!)
    all_goals (try have M := made_new a! a! a! a! a!)
    all_goals (try have L := log_max a! a!)
    all_goals z_ands
    all_goals (try have P := prev_small a! a! a! a! a! a! a! a! (by omega) (len_new a! a!))
    all_goals (try have Q := size_small' a! a! a! a! a! a!)
    all_goals (first
      | with_reducible assumption
      | with_reducible exact equal_rfl
      | with_reducible exact knows_pre a! a! a! a! a! a! rfl rfl
      | with_reducible exact knows_prev a! a! a! a! a! a! rfl rfl
      | with_reducible exact knows_new a! a! a! (Nat.lt_trans (size_log a!) (by decide)) a! a! a!
      | with_reducible exact knows_new a! a! a! (size_margin (size_log a!) a!) a! a! a!
      | with_reducible exact knows_new a! a! (UInt32.le_trans a! a!) (size_margin (size_log a!) a!) a! a! a!
      | with_reducible exact remade_new a!
      | with_reducible exact max_new a! a!
      | with_reducible exact only_of a! a! a! a!
      | with_reducible exact remade_same a!
      | with_reducible exact histogram_of a!
      | with_reducible exact same_count a!
      | with_reducible exact describable_new a! a! (by omega) a! a! a! a! a! a! a! a!
      | with_reducible exact (tables_of a! a!).1.1
      | with_reducible exact (tables_of a! a!).1.2
      | with_reducible exact (tables_of a! a!).2
      | with_reducible exact usable_new a! a! a!
      | with_reducible exact single_log a!
      | with_reducible exact len_new a! a!
      | decide
      | omega
      | skip)
go_spec blockEnc.chooseComp.correct
end encgo
