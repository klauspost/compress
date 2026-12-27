import TCB.File
import Bridge.OneBlock
/-! A frame has one content, and the loop that writes its blocks goes from one to the next. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec

/-! ### Assumed -/
theorem Knows.offset {p prev : Prev} (k : Knows p prev) {v ll o : Nat} {r : Prev} (e : Seq.offset v ll p = (o, r)) (h : o ≠ 0) : ∃ r', Seq.offset v ll prev = (o, r') ∧ Knows r r' := by
  obtain ⟨p1, p2, p3⟩ := p; obtain ⟨q1, q2, q3⟩ := prev; obtain ⟨k1, k2, k3⟩ := k
  simp only at k1 k2 k3
  unfold Seq.offset at *
  split at e
  · next c => rw [ite_eq_left c]; cases e; exact ⟨_, rfl, .inr rfl, k1, k2⟩
  · next c =>
    rw [ite_eq_right c]
    generalize (if ll = 0 then v + 1 else v) = m at *
    split at e <;> cases e <;> simp only at h
    · obtain rfl := k1.resolve_left h; exact ⟨_, rfl, .inr rfl, k2, k3⟩
    · obtain rfl := k2.resolve_left h; exact ⟨_, rfl, .inr rfl, k1, k3⟩
    · obtain rfl := k3.resolve_left h; exact ⟨_, rfl, .inr rfl, k1, k2⟩
    · next n1 n2 n3 =>
      obtain rfl := k1.resolve_left (by intro z; subst z; exact h rfl)
      refine ⟨⟨p1 - 1, p1, q2⟩, ?_, .inr rfl, .inr rfl, k2⟩
      first | rfl | (split <;> first | rfl | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd rfl n3)
theorem Knows.resolve : ∀ {l : List Num} {p prev : Prev} {lits : Nat} {q : List Seq.Seq} {r : Prev} {left : Nat}, Knows p prev → resolve l p lits = some (q, r, left) →
    ∃ r', Written.resolve l prev lits = some (q, r', left) ∧ Knows r r'
  | [], p, prev, lits, q, r, left, k, h => by
    simp only [Written.resolve, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨prev, ⟨rfl, rfl, rfl⟩, k⟩
  | a :: l, p, prev, lits, q, r, left, k, h => by
    simp only [Written.resolve] at h ⊢
    generalize eo : Seq.offset a.off a.ll p = z at h; obtain ⟨o, p'⟩ := z
    simp only at h; split at h
    · cases h
    · next c =>
      obtain ⟨r', e', k'⟩ := k.offset eo (fun z => c (.inl z))
      simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨q', r2, k2⟩, h1, h2⟩ := h; cases h2
      obtain ⟨r3, h3, k3⟩ := k'.resolve h1
      rw [e']; simp only; rw [ite_eq_right c, h3]; exact ⟨r3, rfl, k3⟩
theorem assumed : Assumed := by
  rintro window hist p prev r l lits org k ⟨q, left, rest, o, a, b, c⟩
  obtain ⟨r', a', k'⟩ := k.resolve a
  exact ⟨r', ⟨q, left, rest, o, a', b, c⟩, k'⟩

/-! ### The header -/
theorem le_inj {k n m : Nat} (hn : n < 256 ^ k) (hm : m < 256 ^ k) (e : le k n = le k m) : n = m := by
  induction k generalizing n m with
  | zero => simp at hn hm; omega
  | succ k ih =>
    simp only [le, List.cons.injEq] at e
    have := ih (n := n / 256) (m := m / 256) (by rw [Nat.pow_succ] at hn; omega) (by rw [Nat.pow_succ] at hm; omega) e.2
    omega
theorem le_app {k n m : Nat} {x y : List Nat} (hn : n < 256 ^ k) (hm : m < 256 ^ k) (e : le k n ++ x = le k m ++ y) : n = m ∧ x = y := by
  obtain ⟨a, b⟩ := List.append_inj e (by rw [le_length, le_length]); exact ⟨le_inj hn hm a, b⟩
theorem DictId.lt {d i s} (h : DictId d i s) : d < 4 := by cases h <;> decide
theorem ContentSize.lt {g f n s} (h : ContentSize g f n s) : f < 4 := by cases h <;> decide
theorem DictId.uniq {d i i' s s' x y} (h : DictId d i s) (h' : DictId d i' s') (e : s ++ x = s' ++ y) : i = i' ∧ s = s' ∧ x = y := by
  cases h <;> cases h'
  · exact ⟨rfl, rfl, e⟩
  all_goals (obtain ⟨rfl, rfl⟩ := le_app (by omega) (by omega) e; exact ⟨rfl, rfl, rfl⟩)
theorem ContentSize.one' {g f n n' s s' x y} (h : ContentSize g f n s) (h' : ContentSize g f n' s') (e : s ++ x = s' ++ y) : n = n' ∧ s = s' ∧ x = y := by
  cases h <;> cases h'
  · exact ⟨rfl, rfl, e⟩
  · simp_all
  · simp_all
  all_goals (obtain ⟨rfl, rfl⟩ := le_app (by omega) (by omega) e; exact ⟨rfl, rfl, rfl⟩)
theorem Heads.one {h h' : Head} {out out' x y : List Nat} (A : Heads h out) (B : Heads h' out') (e : out ++ x = out' ++ y) : h = h' ∧ out = out' ∧ x = y := by
  obtain ⟨g, f, d, w, i, s, a1, a2, a3, rfl⟩ := A; obtain ⟨g', f', d', w', i', s', b1, b2, b3, rfl⟩ := B
  have l1 := a2.lt; have l2 := a3.lt; have l3 := b2.lt; have l4 := b3.lt
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨e0, e⟩ := e
  have k : f = f' ∧ g = g' ∧ h.sum = h'.sum ∧ d = d' := by
    cases g <;> cases g' <;> cases h1 : h.sum <;> cases h2 : h'.sum <;> simp only [h1, h2, Bool.toNat_true, Bool.toNat_false] at e0 <;> first | (exfalso; omega) | exact ⟨by omega, rfl, rfl, by omega⟩
  obtain ⟨rfl, rfl, k3, rfl⟩ := k
  obtain ⟨hw, hs, hi, hc⟩ := h; obtain ⟨hw', hs', hi', hc'⟩ := h'
  simp only at *; subst k3
  cases a1 with
  | single =>
    cases b1
    obtain ⟨rfl, rfl, e2⟩ := a2.uniq b2 (by simpa using e)
    obtain ⟨rfl', rfl, rfl⟩ := a3.one' b3 e2; cases rfl'; exact ⟨rfl, rfl, rfl⟩
  | window he hm =>
    cases b1 with | window he' hm' =>
    rename_i ea ma eb mb
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; obtain ⟨e1, e⟩ := e
    obtain rfl : ea = eb := by omega
    obtain rfl : ma = mb := by omega
    obtain ⟨rfl, rfl, e2⟩ := a2.uniq b2 e
    obtain ⟨rfl, rfl, rfl⟩ := a3.one' b3 e2; exact ⟨rfl, rfl, rfl⟩

/-! ### The blocks -/
def Step (window dict : Nat) (last : Bool) (a : At) (out : List Nat) (b : At) : Prop := ∃ k l lits org r, Block last a.keeps k out l lits ∧ (∃ w, Makes w a.hist a.prev l lits org r) ∧ b = ⟨k, r, a.hist ++ org⟩
inductive Run (window dict : Nat) : Bool → At → List Nat → At → Prop
  | one {last a x b} : Step window dict last a x b → Run window dict last a x b
  | cons {last a x b y c} : Step window dict false a x b → Run window dict last b y c → Run window dict last a (x ++ y) c
theorem Run.append {window dict a x b last y c} (A : Run window dict false a x b) (B : Run window dict last b y c) : Run window dict last a (x ++ y) c := by
  generalize hl : false = l at A
  induction A with
  | one s => subst hl; exact .cons s B
  | cons s _ ih => rw [List.append_assoc]; exact .cons s (ih B)
theorem Steps.run {window dict last a x b} (A : Steps window dict last a x b) : Run window dict last a x b := by
  induction A with
  | one B _ M => exact .one ⟨_, _, _, _, _, B, ⟨_, M⟩, rfl⟩
  | more _ _ p q => exact p.append q
theorem exec_any {w w'} : ∀ {q : List Seq.Seq} {l o : List (BitVec 8)} {x y}, exec w q l o = some x → exec w' q l o = some y → x = y
  | [], _, _, _, _, h, h' => Option.some.inj (h.symm.trans h')
  | a :: q, l, o, x, y, h, h' => by
    simp only [exec] at h h'; split at h
    · cases h
    · split at h'
      · cases h'
      · exact exec_any h h'
theorem makes_any {w w' hist prev l l' lits a b r r'} (s : Same l l') (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) (M : Makes w hist prev l lits a r) (N : Makes w' hist prev l' lits b r') : b = a ∧ r' = r := by
  obtain ⟨q, k, t, o, x, y, z⟩ := M; obtain ⟨q', k', t', o', x', y', z'⟩ := N
  cases s _ _ _ _ x x'
  cases exec_any y y'
  exact ⟨(oct_inj ha hb (List.append_cancel_left (z.symm.trans z'))).symm, rfl⟩
theorem Step.unique {window dict window' dict' last last' a b b' o o' x y} (g : a.keeps.Good) (ho : ∀ v ∈ o, v < 256) (hb : ∀ v ∈ b.hist, v < 256) (hb' : ∀ v ∈ b'.hist, v < 256)
    (A : Step window dict last a o b) (B : Step window' dict' last' a o' b') (e : o ++ x = o' ++ y) : o' = o ∧ y = x ∧ last' = last ∧ b' = b ∧ b.keeps.Good := by
  obtain ⟨k, l, lits, org, r, A, ⟨w, M⟩, rfl⟩ := A; obtain ⟨k', l', lits', org', r', B, ⟨w', N⟩, rfl⟩ := B
  obtain ⟨rfl, rfl, rfl, rfl, rfl, s⟩ := A.one g ho B e
  obtain ⟨rfl, rfl⟩ := makes_any s (fun v h => hb v (List.mem_append.2 (.inr h))) (fun v h => hb' v (List.mem_append.2 (.inr h))) M N
  exact ⟨rfl, rfl, rfl, rfl, A.good g⟩
theorem Run.grows {window dict last a x b} (A : Run window dict last a x b) : ∀ v ∈ a.hist, v ∈ b.hist := by
  induction A with
  | one s => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := s; exact fun v h => List.mem_append.2 (.inl h)
  | cons s _ ih => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := s; exact fun v h => ih v (List.mem_append.2 (.inl h))
theorem Run.unique {window dict window' dict' a b o x} (A : Run window dict true a o b) : ∀ {b' o' y}, a.keeps.Good → (∀ v ∈ o, v < 256) → (∀ v ∈ b.hist, v < 256) → (∀ v ∈ b'.hist, v < 256) →
    Run window' dict' true a o' b' → o ++ x = o' ++ y → o' = o ∧ y = x ∧ b' = b := by
  generalize hl : true = l at A
  induction A with
  | one s =>
    intro b' o' y g ho hb hb' B e
    cases B with
    | one t => obtain ⟨p, q, -, r, -⟩ := s.unique g ho hb hb' t e; exact ⟨p, q, r⟩
    | cons t B => rw [List.append_assoc] at e; have := (s.unique g ho hb (fun v h => hb' v (B.grows v h)) t e).2.2.1; subst hl; cases this
  | cons s A ih =>
    intro b' o' y g ho hb hb' B e
    have h1 := fun v h => hb v (A.grows v h)
    rw [List.append_assoc] at e
    cases B with
    | one t => have := (s.unique g (fun v h => ho v (List.mem_append.2 (.inl h))) h1 hb' t e).2.2.1; subst hl; cases this
    | cons t B =>
      rw [List.append_assoc] at e
      obtain ⟨rfl, e', -, rfl, g'⟩ := s.unique g (fun v h => ho v (List.mem_append.2 (.inl h))) h1 (fun v h => hb' v (B.grows v h)) t e
      obtain ⟨rfl, rfl, rfl⟩ := ih g' (fun v h => ho v (List.mem_append.2 (.inr h))) hb hb' B e'.symm
      exact ⟨rfl, rfl, rfl⟩
theorem oneFrame : OneFrame := by
  rintro sum h h' a out out' org org' x y g hh ho ⟨hd, bl, b, H, -, S, hb, rfl⟩ ⟨hd', bl', b', H', -, S', hb', rfl⟩ e
  simp only [List.append_assoc] at e hh
  obtain ⟨rfl, rfl, e2⟩ := H.one H' e
  have k : ∀ v ∈ b.hist, v < 256 := fun v m => hh v (by rw [hb] at m; simp only [List.mem_append] at m ⊢; grind)
  have k' : ∀ v ∈ b'.hist, v < 256 := fun v m => hh v (by rw [hb'] at m; simp only [List.mem_append] at m ⊢; grind)
  obtain ⟨rfl, e', rfl⟩ := S.run.unique g (fun v m => ho v (by simp only [List.mem_append]; exact .inl (.inr m))) k k' S'.run e2
  obtain rfl := List.append_cancel_left (hb.symm.trans hb')
  exact ⟨rfl, rfl, rfl, List.append_cancel_left e'⟩
/-! ### From block to block -/
/-- What `blk.reset` leaves. -/
def Thinks.reset (t : Thinks) : Thinks := { t with dict := none }
theorem Thinks.reset_right {t : Thinks} {h : Keeps} (w : t.lit.Waits t.dict) (r : t.Right h) : t.reset.Right h := by
  refine ⟨?_, r.2⟩
  by_cases c : t.dict = none
  · have := r.1; rw [c] at this; exact this
  · exact .inl (by show (t.lit.standing none).lens = []; unfold Held.standing; rw [ite_eq_left (w c)])
/-- One turn of the loop. -/
theorem turn {w dict last start blocks a d e p l lits org out} (R : blocks = [] ∧ a = start ∨ Steps w dict false start blocks a) (g : d.Right a.keeps) (F : Finds w dict start blocks p l lits org)
    (S : Splits w dict last d e p l lits org out) (wd : d.lit.Waits d.dict) (z : org.length ≤ min w (2 ^ 17)) :
    ∃ b, Steps w dict last start (blocks ++ out) b ∧ b.hist = a.hist ++ org ∧ e.reset.Right b.keeps := by
  obtain ⟨sm, F⟩ := F
  obtain ⟨k, m⟩ := F a R
  obtain ⟨we, -, S⟩ := S sm wd
  obtain ⟨b, s, h, r⟩ := S a g k m z
  refine ⟨b, ?_, h, Thinks.reset_right we r⟩
  rcases R with ⟨rfl, rfl⟩ | R
  · exact s
  · exact .more R s
end Zstd.Written
