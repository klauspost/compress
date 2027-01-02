import TCB.Block
import Bridge.ExeFacts
import Bridge.HeaderFacts
/-! What sequences and literals make, and how the parts of `encodeBlock` make a block. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec
/-! ### How much they make -/
theorem resolve_sums : ∀ {l : List Num} {r : Prev} {n : Nat} {s : List Seq} {r' : Prev} {left : Nat}, resolve l r n = some (s, r', left) →
    (s.map (·.ll)).sum = (l.map (·.ll)).sum ∧ Exe.size s = (l.map (·.ll)).sum + (l.map (·.ml)).sum ∧ (l.map (·.ll)).sum + left = n
  | [], r, n, s, r', left, h => by simp only [resolve, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -, rfl⟩ := h; simp [Exe.size]
  | q :: l, r, n, s, r', left, h => by
    simp only [resolve] at h
    split at h
    · cases h
    · rename_i c
      obtain ⟨⟨s1, r1, n1⟩, e, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      have := resolve_sums e
      simp only [Exe.size, List.map_cons, List.sum_cons] at this ⊢
      omega
variable {window : Nat} {hist lits org : List Nat} {prev r : Prev} {l : List Num}
theorem Makes.sizes (h : Makes window hist prev l lits org r) : org.length = lits.length + (l.map (·.ml)).sum ∧ (l.map (·.ll)).sum ≤ lits.length := by
  obtain ⟨s, left, rest, o, a, b, c⟩ := h
  have x := resolve_sums a
  have y := Exe.exec_length b
  have z := congrArg List.length c
  simp only [List.length_append, List.length_map] at y z
  omega
theorem limits : Limits := fun most window hist prev r l lits org out h z s => by
  have := h.sizes.1
  exact ⟨⟨by omega, by omega⟩, ⟨by simpa using z, by omega⟩⟩
theorem oct_inj {a b : List Nat} (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) (h : a.map (BitVec.ofNat 8) = b.map (BitVec.ofNat 8)) : a = b := by
  have k : ∀ {a : List Nat}, (∀ x ∈ a, x < 256) → (a.map (BitVec.ofNat 8)).map BitVec.toNat = a := fun {a} ha => by
    rw [List.map_map]; exact (List.map_congr_left fun x m => by simp [Nat.mod_eq_of_lt (ha x m)]).trans (List.map_id a)
  rw [← k ha, h, k hb]
theorem Makes.none (h : Makes window hist prev [] lits org r) (ha : ∀ x ∈ lits, x < 256) (hb : ∀ x ∈ org, x < 256) : lits = org := by
  obtain ⟨s, left, rest, o, a, b, c⟩ := h
  simp only [resolve, Option.some.injEq, Prod.mk.injEq] at a; obtain ⟨rfl, -, -⟩ := a
  simp only [exec, Option.some.injEq, Prod.mk.injEq] at b; obtain ⟨rfl, rfl⟩ := b
  exact oct_inj ha hb (List.append_cancel_left c)
theorem copy_one {x : BitVec 8} : ∀ (n : Nat) (o : List (BitVec 8)), Seq.copy 1 n (o ++ [x]) = o ++ [x] ++ List.replicate n x
  | 0, o => by simp [Seq.copy]
  | n + 1, o => by
    have g : (o ++ [x]).getD ((o ++ [x]).length - 1) 0 = x := by simp [List.getD_eq_getElem?_getD]
    rw [Seq.copy, g, copy_one n (o ++ [x])]
    simp [List.replicate_succ]
/-- A match behind at most one literal that repeats the byte in front of it. -/
theorem Makes.same {ll ml : Nat} (h : Makes window hist prev [⟨ll, ml, 4⟩] lits org r) (hl : ll = lits.length) (h1 : lits.length ≤ 1) (hb : ∀ x ∈ org, x < 256) (p : 0 < org.length) :
    org = List.replicate (ml + ll) (org.headD 0) := by
  subst hl
  obtain ⟨s, left, rest, o, a, b, c⟩ := h
  have q : offset 4 lits.length prev = (1, ⟨1, prev.r1, prev.r2⟩) := rfl
  simp only [resolve, q, Nat.lt_irrefl, or_false, Nat.one_ne_zero, ite_false, Option.map_some, Option.some.injEq, Prod.mk.injEq] at a
  obtain ⟨rfl, -, -⟩ := a
  simp only [exec] at b
  split at b
  · cases b
  · rename_i g
    simp only [Option.some.injEq, Prod.mk.injEq] at b
    obtain ⟨rfl, rfl⟩ := b
    have e : ∃ x, org.map (BitVec.ofNat 8) = List.replicate (ml + lits.length) x := by
      rw [List.drop_of_length_le (by simp), List.append_nil, List.take_of_length_le (by simp)] at c
      match lits, h1 with
      | [], _ =>
        rcases List.eq_nil_or_concat (hist.map (BitVec.ofNat 8)) with e | ⟨h', x, e⟩
        · rw [e] at g; simp at g
        · rw [List.concat_eq_append] at e
          rw [List.map_nil, List.append_nil, e, copy_one] at c
          exact ⟨x, (List.append_cancel_left c).symm⟩
      | [v], _ =>
        rw [List.map_cons, List.map_nil, copy_one, List.append_assoc] at c
        exact ⟨_, (List.append_cancel_left c).symm⟩
    obtain ⟨x, e⟩ := e
    have e' : org = List.replicate (ml + lits.length) x.toNat := oct_inj hb (fun y m => by rw [List.eq_of_mem_replicate m]; exact x.isLt) (by rw [e]; simp)
    have n : 0 < ml + lits.length := by rw [e'] at p; simpa using p
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt n)
    have d : org.headD 0 = x.toNat := by rw [e', hk]; rfl
    rw [d]; exact e'
/-! ### Blocks -/
variable {last : Bool} {d e w : Held} {dict dict' : Option Held} {old new : Part → Option Kept} {k : Part → Kept} {out sect front stream : List Nat}
theorem Front.more {had : Part → Option Kept} {n : Nat} (o : ∀ p t, old p = some t → had p = some t) (h : Front old n k front) : Front had n k front := by
  obtain ⟨m, b, a, e⟩ := h
  refine ⟨m, b, fun p => ?_, e⟩
  have a := a p
  have o := o p
  generalize m p = m', b p = b', k p = k', old p = q at a o ⊢
  cases a with
  | predefined => exact .predefined
  | rle h => exact .rle h
  | fse a b c d e => exact .fse a b c d e
  | again a => exact .again (o _ a)
theorem Alone.carries {t : Part → Option Kept} (a : Alone last d dict e dict' out lits) : Carries last ⟨d, dict, t⟩ ⟨e, dict', t⟩ out [] lits := fun h r => by
  obtain ⟨h', b, s, g⟩ := a h r.1
  exact ⟨h', b, g, fun p k x => by rw [s]; exact r.2 p k x⟩
theorem Carries.after {a b c : Thinks} {l : List Num} (s : ∀ h, a.Right h → b.Right h) (g : Carries last b c out l lits) : Carries last a c out l lits := fun h r => g h (s h r)
theorem Continues.carries (c : Continues d dict e none sect lits) (n : l ≠ []) (f : Front old l.length k front) (s : Says k l stream) (z : (sect ++ (front ++ stream)).length ≤ 2 ^ 17)
    (t : ∀ p x, new p = some x → x = k p) : Carries last ⟨d, dict, old⟩ ⟨e, none, new⟩ (top last 2 (sect ++ (front ++ stream)).length ++ (sect ++ (front ++ stream))) l lits := fun h r => by
  obtain ⟨h', a, g⟩ := c h.tree r.1
  exact ⟨⟨h', fun p => some (k p)⟩, .compressed z a (.inr ⟨n, k, front, stream, f.more r.2, s, rfl, rfl⟩), g, fun p x y => by rw [t p x y]⟩
theorem carries_raw {t : Part → Option Kept} (s : ∀ h, (d.standing dict).Agrees h → (e.standing dict').Agrees h) (z : org.length ≤ 2 ^ 17) :
    Carries last ⟨d, dict, t⟩ ⟨e, dict', t⟩ (top last 0 org.length ++ org) [] org := fun h r => ⟨h, .raw z, s _ r.1, r.2⟩
theorem carries_rle {t : Part → Option Kept} {v n : Nat} (p : 0 < n) (z : n ≤ 2 ^ 17) : Carries last ⟨d, dict, t⟩ ⟨d, dict, t⟩ (top last 1 n ++ [v]) [] (List.replicate n v) := fun h r => ⟨h, .rle p z, r⟩
end Zstd.Written
