import encgo.encgo_gen
import fencgo.state
/-! zstd's `bitWriter` and `cState`, which are fse's but for 32 bits at a time and a table for one code, and `setBits`. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
local macro "b!" : term => `((by assumption))
/-- zstd's `bitWriter` as fse's, which is the same. -/
abbrev fse (b : bitWriter) : fencgo.bitWriter := ⟨b.bitContainer, b.nBits, b.out⟩
/-- And a `symbolTransform`, which has a longer number in fse. -/
abbrev fseT (t : symbolTransform) : fencgo.symbolTransform := ⟨conv t.deltaFindState, t.deltaNbBits⟩
/-- `clean` of the same writer. -/
theorem clean_fse {c : bitWriter} (h : fencgo.clean (fse c)) : clean c := h
theorem mask32_at {n : UInt8} (h : (n.toNat : Int) ≤ 31) : (bitMask32.data[(conv (n &&& 31) : Int64).toInt.toNat]!).toNat = 2 ^ n.toNat - 1 ∧ 0 ≤ (conv (n &&& 31) : Int64).toInt ∧ (conv (n &&& 31) : Int64).toInt < bitMask32.data.size := by
  have k : ∀ n : Fin 32, (bitMask32.data[(conv (UInt8.ofNat n.val &&& 31) : Int64).toInt.toNat]!).toNat = 2 ^ n.val - 1 ∧ 0 ≤ (conv (UInt8.ofNat n.val &&& 31) : Int64).toInt ∧
    (conv (UInt8.ofNat n.val &&& 31) : Int64).toInt < bitMask32.data.size := by decide +kernel
  have := k ⟨n.toNat, by omega⟩
  simpa using this
theorem mask32_val {v : UInt32} {n : UInt8} (h : (n.toNat : Int) ≤ 31) : (conv (v &&& bitMask32.data[(conv (n &&& 31) : Int64).toInt.toNat]!) : UInt64).toNat = v.toNat % 2 ^ n.toNat := by
  rw [conv32_64, UInt32.toNat_and, (mask32_at h).1, Nat.and_two_pow_sub_one_eq_mod]
theorem bitWriter.addBits16NC.correct : bitWriter.addBits16NC.spec := by
  intro b v n
  vcgen [bitWriter.addBits16NC]
  all_goals w_ptr b
  · exact (fencgo.mask_at a!).2.1
  · exact (fencgo.mask_at a!).2.2
  · exact (fencgo.add_of (b := fse b) b! b! (fencgo.mask_val a!)).1
  · exact (fencgo.add_of (b := fse b) b! b! (fencgo.mask_val a!)).2
go_spec bitWriter.addBits16NC.correct
theorem bitWriter.addBits32NC.correct : bitWriter.addBits32NC.spec := by
  intro b v n
  vcgen [bitWriter.addBits32NC]
  all_goals w_ptr b
  · exact (mask32_at a!).2.1
  · exact (mask32_at a!).2.2
  · exact (fencgo.add_num (b := fse b) b! b! (mask32_val a!)).1
  · exact (fencgo.add_num (b := fse b) b! b! (mask32_val a!)).2
go_spec bitWriter.addBits32NC.correct
theorem bitWriter.addBits16Clean.correct : bitWriter.addBits16Clean.spec := by
  intro b v n
  vcgen [bitWriter.addBits16Clean]
  all_goals w_ptr b
  all_goals have room : (b.nBits.toNat : Int) + n.toNat ≤ 64 := by omega
  · exact (fencgo.add_of (b := fse b) b! room (fencgo.one_val a! a!)).1
  · exact (fencgo.add_of (b := fse b) b! room (fencgo.one_val a! a!)).2
go_spec bitWriter.addBits16Clean.correct
theorem bitWriter.reset.correct : bitWriter.reset.spec := by
  intro b o
  vcgen [bitWriter.reset]
  all_goals w_ptr b
  all_goals first | assumption | skip
go_spec bitWriter.reset.correct
local macro "z_grown" : tactic => `(tactic| (
  repeat (refine fencgo.Grown.more ?_ b! b! rfl (by decide))
  exact fencgo.Grown.first b! b!))
theorem bitWriter.flush32.correct : bitWriter.flush32.spec := by
  intro b
  vcgen [bitWriter.flush32]
  all_goals w_ptr b
  all_goals first
    | with_reducible assumption
    | exact fencgo.moved_self (b := fse b)
    | exact Int.ofNat_le.2 (Nat.le_of_lt_succ (UInt8.lt_iff_toNat_lt.1 a!))
    | omega
    | (refine clean_fse (fencgo.flush32_of (b := fse b) ?_ b! b! b!).1; z_grown)
    | exact fencgo.less32 a! a!
    | (refine (fencgo.flush32_of (b := fse b) ?_ b! b! b!).2.2; z_grown)
go_spec bitWriter.flush32.correct
theorem bitWriter.flushAlign.correct : bitWriter.flushAlign.spec := by
  intro b
  vcgen [bitWriter.flushAlign]
  all_goals w_ptr b
  all_goals first
    | with_reducible assumption
    | exact fencgo.aligning_zero (b := fse b)
    | exact Int.natCast_nonneg _
    | exact fencgo.aligning_all (b := fse b) b! b! b! b!
    | exact fencgo.aligning_room (b := fse b) b! b! b! a!
    | exact fencgo.aligning_next (b := fse b) b! b! b! b! b! b!
    | (have q := fencgo.next_nat b!; have l := UInt8.lt_iff_toNat_lt.1 (b! : _ < (b.nBits + 7) >>> 3); omega)
go_spec bitWriter.flushAlign.correct
theorem bitWriter.close.correct : bitWriter.close.spec := by
  intro b
  vcgen [bitWriter.close]
  all_goals w_ptr b
  all_goals first
    | with_reducible assumption
    | exact fencgo.closed_of (b := fse b) (c := fse _) b! b!
    | (have h : (Option.getD _ default : bitWriter).out.data.size = b.out.data.size := fencgo.added_out (b := fse b) (c := fse _) b!; omega)
go_spec bitWriter.close.correct
theorem conv16i_32 (x : Int16) : (conv x : Int32).toInt = x.toInt := conv16i_32i x
theorem lands_fse {t : Slice UInt16} {f : symbolTransform} (h : lands t f) (n : ¬ t.data.size = 1) : fencgo.lands t (fseT f) := by
  have h := h.resolve_left n
  unfold fencgo.lands; dsimp only; rw [conv16i_32i]; exact h
theorem landed_fse {t : Slice UInt16} {f : symbolTransform} {s : UInt16} (h : fencgo.landed t (fseT f) s) (n : ¬ t.data.size = 1) : landed t t f s := by
  unfold landed; rw [ite_eq_right n]
  unfold fencgo.landed at h; dsimp only at h; rw [conv16i_32i] at h; exact ⟨rfl, h⟩
/-- Go's sum for the place, which is fse's. -/
theorem init_at {t : Slice UInt16} {f : symbolTransform} (h : lands t f) (n : ¬ t.len = 1) :
    0 ≤ (conv (fencgo.startAt (fseT f)) : Int64).toInt ∧ (conv (fencgo.startAt (fseT f)) : Int64).toInt < t.data.size ∧ landed t t f t.data[(conv (fencgo.startAt (fseT f)) : Int64).toInt.toNat]! := by
  have n : ¬ t.data.size = 1 := fun q => n (Int64.toInt_inj.1 (by rw [len_int, q]; rfl))
  have h := fencgo.lands.at (lands_fse h n)
  exact ⟨h.1, h.2.1, landed_fse h.2.2 n⟩
theorem one_state {t a : Slice UInt16} {f : symbolTransform} (n : t.len = 1) (z : a.data.size = t.data.size) (h : ∀ k : Nat, a.data[k]! = if k = (0 : Int64).toInt.toNat then 0 else t.data[k]!) : landed t a f 0 := by
  have n : t.data.size = 1 := by have := congrArg Int64.toInt n; rw [len_int] at this; change _ = (1 : Int) at this; omega
  unfold landed; rw [ite_eq_left n]; exact ⟨rfl, z.trans n, by rw [h]; rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem cState.init.correct : cState.init.spec := by
  intro c t f
  vcgen [cState.init]
  all_goals (rcases t with _ | t)
  all_goals w_ptr c
  all_goals first
    | with_reducible assumption
    | with_reducible exact one_state a! a! a!
    | (with_reducible show _ ≤ Int64.toInt 0; decide)
    | (have q := init_at a! a!; dsimp only [fencgo.startAt, fseT] at q; with_reducible first | exact q.1 | exact q.2.1 | exact q.2.2)
    | (have := congrArg Int64.toInt (b! : _ = (1 : Int64)); rw [len_int] at this; change _ = (1 : Int) at this; first | omega | (show (0 : Int) < _; omega))
    | skip
go_spec cState.init.correct
theorem flush_all {b c d : bitWriter} {v : UInt16} {n : UInt8} (h : moved b c) (g : added c d v n) : flushed b d v n :=
  ⟨_, ⟨_, _, h, g, fencgo.moved_self (b := fse d)⟩, rfl⟩
theorem flush_bits {c d : bitWriter} {v : UInt16} {n : UInt8} (g : added c d v n) (h : (c.nBits.toNat : Int) ≤ 31) (l : (n.toNat : Int) ≤ 9) : (d.nBits.toNat : Int) ≤ 40 := by
  have : d.nBits.toNat = c.nBits.toNat + n.toNat := g.2.1
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem cState.flush.correct : cState.flush.spec := by
  intro c w n
  vcgen [cState.flush]
  all_goals w_ptr c
  all_goals (rcases w with _ | w)
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first
    | exact absurd True.intro a!
    | with_reducible assumption
    | with_reducible exact flush_all a! a!
    | with_reducible exact flush_bits a! a! a!
    | omega
    | skip
go_spec cState.flush.correct
/-! ### `setBits` -/
variable {s v : fseEncoder} {x : Slice UInt8} {a : Slice symbolTransform} {i : Int64} {m u : UInt8}
theorem otherwise_refl : otherwise s s := ⟨rfl, rfl, fun _ => rfl⟩
theorem otherwise_max (O : otherwise s v) : otherwise s { v with maxBits := m } := ⟨congrArg (fun e : fseEncoder => { e with maxBits := m }) O.1, O.2⟩
/-- One symbol gets its bits. -/
theorem otherwise_set {j : Nat} (O : otherwise s v) (z : a.data.size = v.ct.symbolTT.data.size) (h : ∀ k : Nat, a.data[k]! = if k = j then { v.ct.symbolTT.data[j]! with outBits := u } else v.ct.symbolTT.data[k]!) :
    otherwise s { v with ct := { v.ct with symbolTT := a }, maxBits := m } := by
  refine ⟨congrArg (fun e : fseEncoder => { e with ct := { e.ct with symbolTT := a }, maxBits := m }) O.1, z.trans O.2.1, fun k => ?_⟩
  dsimp only; rw [h]; split
  · rename_i e; subst e; rw [O.2.2 k]
  · exact O.2.2 k
theorem extra_start : extra s s x 0 := fun k _ => rfl
theorem extra_zero : extra s { s with maxBits := m } x 0 := fun k _ => rfl
theorem extra_set {n : UInt16} (E : extra s v x i) (hi : i < conv n) (h0 : 0 ≤ i.toInt) (h : ∀ k : Nat, a.data[k]! = if k = i.toInt.toNat then { v.ct.symbolTT.data[i.toInt.toNat]! with outBits := u } else v.ct.symbolTT.data[k]!)
    (w : i.toInt.toNat < 256 → u.toNat = if x.data.size = 0 then i.toInt.toNat else (x.data[i.toInt.toNat]!).toNat) : extra s { v with ct := { v.ct with symbolTT := a }, maxBits := m } x (i + 1) := by
  have e : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by have := next_lt hi; omega
  intro k hk
  rw [e]; dsimp only; rw [h]
  by_cases q : k = i.toInt.toNat
  · subst q; rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _)]; exact w hk
  · rw [ite_eq_right q, E k hk]; by_cases l : k < i.toInt.toNat
    · rw [ite_eq_left l, ite_eq_left (show k < i.toInt.toNat + 1 by omega)]
    · rw [ite_eq_right l, ite_eq_right (show ¬ k < i.toInt.toNat + 1 by omega)]
theorem size_zero (h : x.len = 0) : x.data.size = 0 := by have := congrArg Int64.toInt h; rw [len_int] at this; change _ = (0 : Int) at this; omega
theorem size_pos (h : ¬ x.len = 0) : ¬ x.data.size = 0 := fun q => h (Int64.toInt_inj.1 (by rw [len_int, q]; rfl))
theorem from_none (h : x.len = 0) (h0 : 0 ≤ i.toInt) : i.toInt.toNat < 256 → (conv i : UInt8).toNat = if x.data.size = 0 then i.toInt.toNat else (x.data[i.toInt.toNat]!).toNat := fun l => by
  rw [ite_eq_left (size_zero h)]; exact convi_8 h0 (by omega)
theorem from_list (h : ¬ x.len = 0) : i.toInt.toNat < 256 → (x.data[i.toInt.toNat]!).toNat = if x.data.size = 0 then i.toInt.toNat else (x.data[i.toInt.toNat]!).toNat := fun _ => by rw [ite_eq_right (size_pos h)]
theorem extras_of (E : extra s v x i) (r : ¬ s.useRLE = true) (hi : ¬ i < conv s.symbolLen) (h : i.toInt ≤ (conv s.symbolLen : Int64).toInt ∨ i.toInt = 0) (l : 1 ≤ (s.symbolLen.toNat : Int)) : extras s { v with maxBits := m } x := by
  have e : i.toInt.toNat = s.symbolLen.toNat := by rw [Int64.lt_iff_toInt_lt] at hi; rw [conv16_i] at hi h; omega
  intro k hk
  have := E k hk
  rw [e] at this; refine this.trans ?_
  by_cases l : k < s.symbolLen.toNat
  · rw [ite_eq_left l, ite_eq_left (Or.inr ⟨Bool.eq_false_iff.2 r, l⟩)]
  · rw [ite_eq_right l, ite_eq_right fun q => q.elim (fun q => r q.1) fun q => l q.2]
theorem extras_one (r : s.useRLE = true) (h : ∀ k : Nat, a.data[k]! = if k = (conv s.rleVal : Int64).toInt.toNat then { s.ct.symbolTT.data[(conv s.rleVal : Int64).toInt.toNat]! with outBits := u } else s.ct.symbolTT.data[k]!)
    (w : u.toNat = if x.data.size = 0 then s.rleVal.toNat else (x.data[s.rleVal.toNat]!).toNat) : extras s { s with ct := { s.ct with symbolTT := a }, maxBits := m } x := by
  have e : (conv s.rleVal : Int64).toInt.toNat = s.rleVal.toNat := by rw [conv8_i]; omega
  intro k hk
  dsimp only; rw [h, e]
  by_cases q : k = s.rleVal.toNat
  · subst q; rw [ite_eq_left rfl, ite_eq_left (Or.inl ⟨r, rfl⟩)]; exact w
  · rw [ite_eq_right q, ite_eq_right fun g => g.elim (fun g => q g.2) fun g => absurd (r.symm.trans g.1) (by decide)]
theorem from_none_one (h : x.len = 0) : s.rleVal.toNat = if x.data.size = 0 then s.rleVal.toNat else (x.data[s.rleVal.toNat]!).toNat := by rw [ite_eq_left (size_zero h)]
theorem from_list_one (h : ¬ x.len = 0) : (x.data[(conv s.rleVal : Int64).toInt.toNat]!).toNat = if x.data.size = 0 then s.rleVal.toNat else (x.data[s.rleVal.toNat]!).toNat := by
  rw [ite_eq_right (size_pos h), show (conv s.rleVal : Int64).toInt.toNat = s.rleVal.toNat by rw [conv8_i]; omega]
theorem set_idx {n : UInt16} (O : otherwise s v) (z : (s.ct.symbolTT.data.size : Int) = 256) (hi : i < conv n) (l : (n.toNat : Int) ≤ 256) : i.toInt < (v.ct.symbolTT.data.size : Int) := by
  rw [O.2.1, z]; rw [Int64.lt_iff_toInt_lt, conv16_i] at hi; omega
theorem bits_idx {n : UInt16} {r : UInt8} (h : ¬ x.len = 0) {q : Bool} (o : (x.data.size : Int) = 0 ∨ (n.toNat : Int) ≤ (x.data.size : Int) ∧ (¬ q = true ∨ (r.toNat : Int) < (x.data.size : Int))) :
    (∀ i : Int64, i < conv n → i.toInt < (x.data.size : Int)) ∧ (q = true → (conv r : Int64).toInt < (x.data.size : Int)) := by
  have := size_pos h
  rcases o with o | ⟨o, p⟩
  · omega
  · exact ⟨fun i hi => by rw [Int64.lt_iff_toInt_lt, conv16_i] at hi; omega, fun h => by rw [conv8_i]; exact p.resolve_left fun n => n h⟩
theorem step_nums {n : UInt16} (hi : i < conv n) (h0 : 0 ≤ i.toInt) : ((conv n : Int64).toInt - (i + 1).toInt).toNat < ((conv n : Int64).toInt - i.toInt).toNat ∧ 0 ≤ (i + 1).toInt ∧ ((i + 1).toInt ≤ (conv n : Int64).toInt ∨ (i + 1).toInt = 0) := by
  have := next_lt hi; rw [Int64.lt_iff_toInt_lt] at hi; omega
theorem not_set {P : Prop} (o : s.reUsed = true ∨ s.preDefined = true) (a : ¬ s.preDefined = true) (b : ¬ s.reUsed = true) : P := (o.elim b a).elim
set_option maxHeartbeats 0 in
theorem fseEncoder.setBits.correct : fseEncoder.setBits.spec := by
  intro s x
  vcgen [fseEncoder.setBits]
  all_goals w_ptr s
  all_goals (try subst_vars)
  all_goals first
    | with_reducible assumption
    | with_reducible contradiction
    | with_reducible exact not_set a! a! a!
    | with_reducible exact otherwise_refl
    | with_reducible exact otherwise_max a!
    | with_reducible exact otherwise_max otherwise_refl
    | with_reducible exact otherwise_set a! a! a!
    | with_reducible exact otherwise_set otherwise_refl a! a!
    | with_reducible exact extra_start
    | with_reducible exact extra_zero
    | with_reducible exact extra_set a! a! a! a! (from_none a! a!)
    | with_reducible exact extra_set a! a! a! a! (from_list a!)
    | with_reducible exact extras_of a! a! a! a! a!
    | with_reducible exact extras_one a! a! (from_none_one a!)
    | with_reducible exact extras_one a! a! (from_list_one a!)
    | with_reducible exact set_idx a! a! a! a!
    | with_reducible exact (bits_idx a! a!).1 _ a!
    | with_reducible exact (bits_idx a! a!).2 a!
    | with_reducible exact (step_nums a! a!).1
    | with_reducible exact (step_nums a! a!).2.1
    | with_reducible exact (step_nums a! a!).2.2
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; omega)
    | exact Int.le_refl _
    | exact .inr rfl
    | skip
go_spec fseEncoder.setBits.correct
end encgo
