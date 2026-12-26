import Bridge.InputSpec
import Bridge.HuffLoop4
/-! Reading what `InputSpec` says is written. A reader goes through the numbers and keeps one fact: the input begins with a table exactly if
the rest of it is a rest of one. -/
namespace Zstd.Input
open Zstd.Fse (cells)

/-- `N` has the bits `bs` from bit `p` on. -/
def Has (N p : Nat) (bs : List Bool) : Prop := ∀ i, i < bs.length → N.testBit (p + i) = bs.getD i false
theorem has_nil {N p} : Has N p [] := fun _ h => absurd h (Nat.not_lt_zero _)
theorem has_append {N p a b} : Has N p (a ++ b) ↔ Has N p a ∧ Has N (p + a.length) b := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by rw [List.length_append]; omega)
      rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi]
    · have := h (a.length + i) (by rw [List.length_append]; omega)
      rw [Nat.add_assoc, this]; simp [List.getD_eq_getElem?_getD, List.getElem?_append, show ¬ a.length + i < a.length by omega]
  · rintro ⟨h1, h2⟩ i hi
    rw [List.length_append] at hi
    by_cases h : i < a.length
    · rw [h1 i h]; simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
    · have := h2 (i - a.length) (by omega)
      rw [show p + i = p + a.length + (i - a.length) by omega, this]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
@[simp] theorem low_length {v n} : (low v n).length = n := by simp [low]
theorem has_low {N p v n} : Has N p (low v n) ↔ N / 2 ^ p % 2 ^ n = v % 2 ^ n := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < n
    · have := h i (by simpa using hi)
      rw [Nat.add_comm i p, this]; simp [low, List.getD_eq_getElem?_getD, hi]
    · simp [hi]
  · intro h i hi
    have hi : i < n := by simpa using hi
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hi, decide_true, Bool.true_and] at this
    rw [Nat.add_comm p i, this]; simp [low, List.getD_eq_getElem?_getD, hi]

/-! ## One number -/
def width (most : Nat) : Nat := most.log2 + 1
def short (most : Nat) : Nat := 2 ^ width most - 1 - most
/-- The number that the next `width most` bits, `x`, begin with, and how many bits it has. -/
def val (most x : Nat) : Nat := if x % 2 ^ (width most - 1) < short most then x % 2 ^ (width most - 1) else if x < 2 ^ (width most - 1) then x else x - short most
def size (most x : Nat) : Nat := if x % 2 ^ (width most - 1) < short most then width most - 1 else width most

theorem width_of {most : Nat} (h : 1 ≤ most) : 2 ^ (width most - 1) ≤ most ∧ most < 2 * 2 ^ (width most - 1) ∧ 2 ^ width most = 2 * 2 ^ (width most - 1) := by
  have a := Nat.log2_self_le (n := most) (by omega)
  have b := Nat.lt_log2_self (n := most)
  rw [Nat.pow_succ] at b
  simp only [width, Nat.add_sub_cancel, Nat.pow_succ]; omega
theorem width_eq {most k : Nat} (h1 : 1 ≤ k) (h : 2 ^ (k - 1) ≤ most) (h' : most < 2 * 2 ^ (k - 1)) : width most = k := by
  have : most.log2 = k - 1 := by
    rw [Nat.log2_eq_iff (by have := Nat.two_pow_pos (k - 1); omega)]
    exact ⟨h, by rw [Nat.pow_succ]; omega⟩
  unfold width; omega

/-- The bits at `p` are the number `v`. -/
theorem has_number {N p most v : Nat} (h : 1 ≤ most) (hv : v ≤ most) :
    Has N p (number most v) ↔ val most (N / 2 ^ p % 2 ^ width most) = v ∧ size most (N / 2 ^ p % 2 ^ width most) = (number most v).length := by
  obtain ⟨h1, h2, h3⟩ := width_of h
  have hT := Nat.two_pow_pos (width most - 1)
  have hx : N / 2 ^ p % 2 ^ width most < 2 ^ width most := Nat.mod_lt _ (by omega)
  have hm : N / 2 ^ p % 2 ^ (width most - 1) = N / 2 ^ p % 2 ^ width most % 2 ^ (width most - 1) := by rw [h3, Nat.mod_mul_left_mod]
  have e : number most v = if v < short most then low v (width most - 1) else if v < 2 ^ (width most - 1) then low v (width most) else low (v + short most) (width most) := rfl
  have e2 : short most = 2 * 2 ^ (width most - 1) - 1 - most := by unfold short; rw [h3]
  have w1 : 1 ≤ width most := by unfold width; omega
  rw [e]
  generalize hN : N / 2 ^ p % 2 ^ width most = x at *
  unfold val size
  generalize hT' : 2 ^ (width most - 1) = T at *
  generalize short most = s at *
  have hq : x % T = if x < T then x else x - T := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  split
  · rw [has_low, hT', hm, Nat.mod_eq_of_lt (by omega : v < T), low_length]
    split <;> split at hq <;> (try split) <;> omega
  · split
    · rw [has_low, low_length, h3, Nat.mod_eq_of_lt (by omega : v < 2 * T), show N / 2 ^ p % (2 * T) = x by rw [← h3]; exact hN]
      split <;> split at hq <;> (try split) <;> omega
    · rw [has_low, low_length, h3, Nat.mod_eq_of_lt (by omega : v + s < 2 * T), show N / 2 ^ p % (2 * T) = x by rw [← h3]; exact hN]
      split <;> split at hq <;> (try split) <;> omega
theorem size_le {most x : Nat} : width most - 1 ≤ size most x ∧ size most x ≤ width most := by unfold size; split <;> omega
theorem val_le {most x : Nat} (h : 1 ≤ most) (hx : x < 2 ^ width most) : val most x ≤ most := by
  obtain ⟨h1, h2, h3⟩ := width_of h
  have := Nat.mod_lt x (Nat.two_pow_pos (width most - 1))
  unfold val short; split <;> (try split) <;> omega
/-- A window `w` on the bits at `p`, of which only those below bit `P` are sure to be right, is good enough for a number that ends there. -/
theorem same_number {N p P most w : Nat} (h : 1 ≤ most) (hw : ∀ m, m ≤ width most → p + m ≤ P → w % 2 ^ m = N / 2 ^ p % 2 ^ m) :
    let x := N / 2 ^ p % 2 ^ width most
    (p + size most x ≤ P ∨ p + size most (w % 2 ^ width most) ≤ P) → val most (w % 2 ^ width most) = val most x ∧ size most (w % 2 ^ width most) = size most x := by
  intro x hP
  obtain ⟨h1, h2, h3⟩ := width_of h
  by_cases hf : p + width most ≤ P
  · rw [hw _ (Nat.le_refl _) hf]; exact ⟨rfl, rfl⟩
  · have a := size_le (most := most) (x := x)
    have b := size_le (most := most) (x := w % 2 ^ width most)
    have k : w % 2 ^ (width most - 1) = N / 2 ^ p % 2 ^ (width most - 1) := hw _ (by omega) (by omega)
    have e1 : w % 2 ^ width most % 2 ^ (width most - 1) = w % 2 ^ (width most - 1) := by rw [h3, Nat.mod_mul_left_mod]
    have e2 : x % 2 ^ (width most - 1) = w % 2 ^ (width most - 1) := by rw [k]; show N / 2 ^ p % 2 ^ width most % _ = _; rw [h3, Nat.mod_mul_left_mod]
    have w1 : 1 ≤ width most := by unfold width; omega
    have : w % 2 ^ (width most - 1) < short most := by
      refine Nat.lt_of_not_le fun q => ?_
      have : size most x = width most := by unfold size; rw [e2, ite_eq_right (by omega)]
      have : size most (w % 2 ^ width most) = width most := by unfold size; rw [e1, ite_eq_right (by omega)]
      omega
    unfold val size
    rw [e1, e2, ite_eq_left this, ite_eq_left this]; exact ⟨rfl, rfl⟩

/-! ## The rest of a table -/
/-- `N` has the probabilities `c` from bit `p` to bit `e`, with `most - 1` to give out. -/
def Rest (N most p : Nat) (c : List Int) (e : Nat) : Prop := ∃ bs, Numbers most c bs ∧ Has N p bs ∧ e = p + bs.length
/-- The same from behind a probability of 0, where it says how many more follow. -/
def More (N most p : Nat) (c : List Int) (e : Nat) : Prop :=
  ∃ z c' bs, c = List.replicate z 0 ++ c' ∧ Numbers most c' bs ∧ Has N p (repeats z ++ bs) ∧ e = p + (repeats z ++ bs).length

theorem Rest.done {N p c e} : Rest N 1 p c e ↔ c = [] ∧ e = p := by
  constructor
  · rintro ⟨bs, h, -, he⟩
    cases h with
    | done => exact ⟨rfl, he⟩
    | count h => omega
    | zeros h => omega
  · rintro ⟨rfl, rfl⟩; exact ⟨[], .done, has_nil, rfl⟩
theorem Rest.ne {N most p c e} (h : 1 < most) (r : Rest N most p c e) : c ≠ [] := by
  obtain ⟨bs, h', -, -⟩ := r
  cases h' with
  | done => omega
  | count => exact List.cons_ne_nil _ _
  | zeros => exact List.cons_ne_nil _ _

theorem number_length {most v : Nat} : (number most v).length ≤ width most := by unfold number width; dsimp only; split <;> (try split) <;> rw [low_length] <;> omega

/-- Read one number. -/
theorem Rest.step {N p P most w e : Nat} {c : List Int} (h : 1 < most) (he : e ≤ P)
    (hw : ∀ m, m ≤ width most → p + m ≤ P → w % 2 ^ m = N / 2 ^ p % 2 ^ m) :
    Rest N most p c e ↔ ∃ c', c = ((val most (w % 2 ^ width most) : Int) - 1) :: c' ∧
      if val most (w % 2 ^ width most) = 1 then More N most (p + size most (w % 2 ^ width most)) c' e
      else Rest N (most - cells ((val most (w % 2 ^ width most) : Int) - 1)) (p + size most (w % 2 ^ width most)) c' e := by
  have same := same_number (by omega : 1 ≤ most) hw
  dsimp only at same
  have hle := val_le (most := most) (x := w % 2 ^ width most) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))
  constructor
  · rintro ⟨bs, hn, hb, rfl⟩
    cases hn with
    | done => omega
    | @count _ q c' bs' _ h0 h1 h2 hr =>
      have ⟨a1, a2⟩ := has_append.1 hb
      rw [List.length_append] at he ⊢
      obtain ⟨b1, b2⟩ := (has_number (by omega) (by omega)).1 a1
      obtain ⟨d1, d2⟩ := same (.inl (by rw [b2]; omega))
      rw [d1, d2, b1, b2]
      refine ⟨c', by congr 1; omega, ?_⟩
      rw [ite_eq_right (by omega), show (((q + 1).toNat : Nat) : Int) - 1 = q by omega]
      exact ⟨bs', hr, a2, by omega⟩
    | @zeros _ z c' bs' _ hr =>
      have ⟨a1, a2⟩ := has_append.1 hb
      rw [List.length_append] at he ⊢
      obtain ⟨b1, b2⟩ := (has_number (by omega) (by omega)).1 a1
      obtain ⟨d1, d2⟩ := same (.inl (by rw [b2]; omega))
      rw [d1, d2, b1, b2]
      exact ⟨_, rfl, by rw [ite_eq_left rfl]; exact ⟨z, c', bs', rfl, hr, a2, by omega⟩⟩
  · rintro ⟨c', rfl, hr⟩
    have hs : p + size most (w % 2 ^ width most) ≤ e := by
      split at hr
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; omega
      · obtain ⟨_, _, _, rfl⟩ := hr; omega
    obtain ⟨d1, d2⟩ := same (.inr (by omega))
    rw [d1, d2] at hr
    rw [d1] at hle ⊢
    have ⟨len, hn⟩ : (number most (val most (N / 2 ^ p % 2 ^ width most))).length = size most (N / 2 ^ p % 2 ^ width most) ∧ Has N p (number most (val most (N / 2 ^ p % 2 ^ width most))) := by
      have len : (number most (val most (N / 2 ^ p % 2 ^ width most))).length = size most (N / 2 ^ p % 2 ^ width most) := by
        obtain ⟨h1, h2, h3⟩ := width_of (by omega : 1 ≤ most)
        have hx : N / 2 ^ p % 2 ^ width most < 2 ^ width most := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hx' := Nat.mod_lt (N / 2 ^ p % 2 ^ width most) (Nat.two_pow_pos (width most - 1))
        generalize N / 2 ^ p % 2 ^ width most = x at *
        have hq : x % 2 ^ (width most - 1) = if x < 2 ^ (width most - 1) then x else x - 2 ^ (width most - 1) := by
          split
          · exact Nat.mod_eq_of_lt ‹_›
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        change (if _ < short most then low _ (width most - 1) else if _ < 2 ^ (width most - 1) then low _ (width most) else low _ (width most)).length = _
        unfold val size
        have : short most = 2 * 2 ^ (width most - 1) - 1 - most := by unfold short; rw [h3]
        repeat' split
        all_goals rw [low_length]
        all_goals split at hq <;> omega
      exact ⟨len, (has_number (by omega) hle).2 ⟨rfl, len.symm⟩⟩
    clear d1 d2 same
    generalize val most (N / 2 ^ p % 2 ^ width most) = v at *
    split at hr
    · subst v
      obtain ⟨z, c2, bs, rfl, h1, h2, rfl⟩ := hr
      exact ⟨_, .zeros h h1, has_append.2 ⟨hn, by rw [len]; exact h2⟩, by rw [List.length_append (as := number _ _), len]; omega⟩
    · obtain ⟨bs, h1, h2, rfl⟩ := hr
      refine ⟨number most v ++ bs, ?_, has_append.2 ⟨hn, by rw [len]; exact h2⟩, by rw [List.length_append, len]; omega⟩
      have := Numbers.count (p := (v : Int) - 1) h (by omega) (by omega) (by omega) h1
      rwa [show ((v : Int) - 1 + 1).toNat = v by omega] at this

theorem repeats_three {z : Nat} : repeats (z + 3) = low 3 2 ++ repeats z := by
  unfold repeats
  rw [Nat.add_div_right _ (by omega), Nat.add_mod_right, List.replicate_succ, List.flatten_cons, List.append_assoc]; rfl
theorem repeats_few {z : Nat} (h : z < 3) : repeats z = low z 2 := by
  unfold repeats; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
theorem repeats_length {z : Nat} : 2 ≤ (repeats z).length := by unfold repeats; rw [List.length_append, low_length]; omega

/-- Three more zeros, and it goes on. -/
theorem More.three {N most p P w : Nat} {c : List Int} {e : Nat} (he : e ≤ P) (hw : p + 2 ≤ P → w % 2 ^ 2 = N / 2 ^ p % 2 ^ 2) (h : w % 4 = 3) :
    More N most p c e ↔ ∃ c', c = List.replicate 3 0 ++ c' ∧ More N most (p + 2) c' e := by
  constructor
  · rintro ⟨z, c', bs, rfl, h1, h2, rfl⟩
    have hl := repeats_length (z := z)
    rw [List.length_append] at he
    have hx := hw (by omega)
    by_cases hz : z < 3
    · rw [repeats_few hz] at h2
      have := has_low.1 (has_append.1 h2).1
      omega
    · obtain ⟨y, rfl⟩ : ∃ y, z = y + 3 := ⟨z - 3, by omega⟩
      rw [repeats_three, List.append_assoc] at h2 ⊢
      refine ⟨List.replicate y 0 ++ c', by rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm], y, c', bs, rfl, h1, (has_append.1 h2).2, ?_⟩
      rw [List.length_append, low_length]; omega
  · rintro ⟨_, rfl, z, c', bs, rfl, h1, h2, rfl⟩
    refine ⟨z + 3, c', bs, by rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm], h1, ?_, ?_⟩
    · rw [repeats_three, List.append_assoc]
      refine has_append.2 ⟨has_low.2 ?_, h2⟩
      have := hw (by omega)
      omega
    · rw [repeats_three, List.append_assoc, List.length_append (as := low 3 2), low_length]; omega
/-- The last two bits of a run of zeros. -/
theorem More.last {N most p P w : Nat} {c : List Int} {e : Nat} (he : e ≤ P) (hw : p + 2 ≤ P → w % 2 ^ 2 = N / 2 ^ p % 2 ^ 2) (h : w % 4 ≠ 3) :
    More N most p c e ↔ ∃ c', c = List.replicate (w % 4) 0 ++ c' ∧ Rest N most (p + 2) c' e := by
  have h3 : w % 4 < 3 := by omega
  constructor
  · rintro ⟨z, c', bs, rfl, h1, h2, rfl⟩
    have hl := repeats_length (z := z)
    rw [List.length_append] at he
    have hx := hw (by omega)
    by_cases hz : z < 3
    · rw [repeats_few hz] at h2 ⊢
      have ⟨a, b⟩ := has_append.1 h2
      have := has_low.1 a
      obtain rfl : z = w % 4 := by omega
      exact ⟨c', rfl, bs, h1, b, by rw [List.length_append, low_length]; omega⟩
    · obtain ⟨y, rfl⟩ : ∃ y, z = y + 3 := ⟨z - 3, by omega⟩
      rw [repeats_three, List.append_assoc] at h2
      have := has_low.1 (has_append.1 h2).1
      omega
  · rintro ⟨c', rfl, bs, h1, h2, rfl⟩
    refine ⟨w % 4, c', bs, rfl, h1, ?_, ?_⟩
    · rw [repeats_few h3]
      refine has_append.2 ⟨has_low.2 ?_, h2⟩
      have := hw (by omega)
      omega
    · rw [repeats_few h3, List.length_append, low_length]; omega

/-! ## The whole table -/
theorem Rest.le {N most p c e} (h : Rest N most p c e) : p ≤ e := by obtain ⟨_, _, _, rfl⟩ := h; omega
theorem More.le {N most p c e} (h : More N most p c e) : p + 2 ≤ e := by
  obtain ⟨z, _, _, _, _, _, rfl⟩ := h; have := repeats_length (z := z); rw [List.length_append]; omega

/-- What a reader knows that began at bit `p0` and is at bit `p`: the input has a table, which ends by bit `P`, exactly if that begins with
the probabilities `a`, and the input has the rest of it. With `prev`, the last probability was a 0, and the number of zeros behind it comes next. -/
def Follows (N P L p0 : Nat) (a : List Int) (most p : Nat) (prev : Bool) : Prop :=
  ∀ c e, e ≤ P → (Rest N (2 ^ L + 1) p0 c e ↔ ∃ c', c = a ++ c' ∧ if prev then More N most p c' e else Rest N most p c' e)
variable {N P L p0 most p w : Nat} {a : List Int}
theorem Follows.start : Follows N P L p0 [] (2 ^ L + 1) p0 false := fun c e _ => by simp
theorem Follows.number (h : Follows N P L p0 a most p false) (h1 : 1 < most) (hw : ∀ m, m ≤ width most → p + m ≤ P → w % 2 ^ m = N / 2 ^ p % 2 ^ m)
    {v : Nat} (hv : val most (w % 2 ^ width most) = v) : Follows N P L p0 (a ++ [(v : Int) - 1]) (most - cells ((v : Int) - 1)) (p + size most (w % 2 ^ width most)) (v = 1) := by
  intro c e he
  subst hv
  have k := h1
  have (c' : List Int) := Rest.step (c := c') h1 he hw
  rw [h c e he]
  simp only [Bool.false_eq_true, ite_false, this, decide_eq_true_eq]
  constructor
  · rintro ⟨_, rfl, c', rfl, q⟩
    refine ⟨c', by simp, ?_⟩
    split at q <;> rename_i hv
    · rw [ite_eq_left hv, hv]; exact q
    · rw [ite_eq_right hv]; exact q
  · rintro ⟨c', rfl, q⟩
    refine ⟨_, by simp, c', rfl, ?_⟩
    split at q <;> rename_i hv
    · rw [ite_eq_left hv]; rw [hv] at q; exact q
    · rw [ite_eq_right hv]; exact q
theorem Follows.three (h : Follows N P L p0 a most p true) (hw : p + 2 ≤ P → w % 2 ^ 2 = N / 2 ^ p % 2 ^ 2) (h3 : w % 4 = 3) :
    Follows N P L p0 (a ++ List.replicate 3 0) most (p + 2) true := by
  intro c e he
  have (c' : List Int) := More.three (most := most) (c := c') he hw h3
  rw [h c e he]
  simp only [ite_true, this]
  constructor
  · rintro ⟨_, rfl, c', rfl, q⟩; exact ⟨c', by simp, q⟩
  · rintro ⟨c', rfl, q⟩; exact ⟨_, by rw [List.append_assoc], c', rfl, q⟩
theorem Follows.last (h : Follows N P L p0 a most p true) (hw : p + 2 ≤ P → w % 2 ^ 2 = N / 2 ^ p % 2 ^ 2) (h3 : w % 4 ≠ 3) :
    Follows N P L p0 (a ++ List.replicate (w % 4) 0) most (p + 2) false := by
  intro c e he
  have (c' : List Int) := More.last (most := most) (c := c') he hw h3
  rw [h c e he]
  simp only [ite_true, this, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨_, rfl, c', rfl, q⟩; exact ⟨c', by simp, q⟩
  · rintro ⟨c', rfl, q⟩; exact ⟨_, by rw [List.append_assoc], c', rfl, q⟩
/-- 16 ones are 24 zeros. -/
theorem Follows.ones : ∀ (k : Nat) {a : List Int} {p w : Nat}, Follows N P L p0 a most p true → (∀ m, m ≤ 2 * k → p + m ≤ P → w % 2 ^ m = N / 2 ^ p % 2 ^ m) →
    w % 4 ^ k = 4 ^ k - 1 → Follows N P L p0 (a ++ List.replicate (3 * k) 0) most (p + 2 * k) true
  | 0, a, p, w, h, _, _ => by simpa using h
  | k + 1, a, p, w, h, hw, h1 => by
    have e4 : (4 : Nat) ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; omega
    have h0 : 0 < 4 ^ k := Nat.pow_pos (by omega)
    have m4 : w % 4 ^ (k + 1) % 4 = w % 4 := by rw [e4, Nat.mod_mul_right_mod]
    have := h.three (w := w) (fun q => hw 2 (by omega) q) (by rw [← m4, h1]; omega)
    have := Follows.ones k (w := w / 4) this (fun m hm q => by
      have := congrArg (· / 4) (hw (m + 2) (by omega) (by omega))
      simp only [Nat.pow_add, show (2:Nat) ^ 2 = 4 from rfl] at this
      rw [Nat.mul_comm (2 ^ m) 4, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul] at this
      rw [this, Nat.pow_add]) (by
      have := congrArg (· / 4) h1
      simp only [e4] at this
      rw [Nat.mod_mul_right_div_self] at this
      omega)
    rw [List.append_assoc, List.replicate_append_replicate] at this
    rwa [show 3 * (k + 1) = 3 + 3 * k by omega, show p + 2 * (k + 1) = p + 2 + 2 * k by omega]
theorem Follows.done (h : Follows N P L p0 a 1 p false) {c : List Int} {e : Nat} (he : e ≤ P) : Rest N (2 ^ L + 1) p0 c e ↔ c = a ∧ e = p := by
  rw [h c e he]; simp only [Bool.false_eq_true, ite_false, Rest.done]
  constructor
  · rintro ⟨_, rfl, rfl, rfl⟩; exact ⟨by simp, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨[], by simp, rfl, rfl⟩
theorem Follows.long {prev : Bool} (h : Follows N P L p0 a most p prev) {c : List Int} {e : Nat} (he : e ≤ P) (hc : Rest N (2 ^ L + 1) p0 c e) : a.length ≤ c.length := by
  obtain ⟨c', rfl, -⟩ := (h c e he).1 hc
  rw [List.length_append]; omega
theorem Follows.longer {prev : Bool} (h : Follows N P L p0 a most p prev) (h1 : 1 < most) {c : List Int} {e : Nat} (he : e ≤ P) (hc : Rest N (2 ^ L + 1) p0 c e) :
    a.length < c.length := by
  obtain ⟨c', rfl, q⟩ := (h c e he).1 hc
  have : c' ≠ [] := by
    cases prev with
    | false => exact Rest.ne h1 (by simpa using q)
    | true =>
      obtain ⟨z, c2, bs, rfl, h2, -, -⟩ : More N most p c' e := by simpa using q
      have : c2 ≠ [] := by
        cases h2 with
        | done => omega
        | count => exact List.cons_ne_nil _ _
        | zeros => exact List.cons_ne_nil _ _
      simp [this]
  have := List.length_pos_iff.2 this
  rw [List.length_append]; omega

theorem bits_get : ∀ (l : List Nat) (i : Nat), (bits l).getD i false = (l.getD (i / 8) 0).testBit (i % 8)
  | [], i => by simp [bits]
  | b :: l, i => by
    have e : bits (b :: l) = low b 8 ++ bits l := rfl
    rw [e]
    by_cases h : i < 8
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
      simp [low, h]
    · have := bits_get l (i - 8)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), low_length, ← List.getD_eq_getElem?_getD, this,
        show i / 8 = (i - 8) / 8 + 1 by omega, List.getD_cons_succ, show (i - 8) % 8 = i % 8 by omega]
theorem bits_length : ∀ l : List Nat, (bits l).length = 8 * l.length
  | [] => rfl
  | b :: l => by rw [show bits (b :: l) = low b 8 ++ bits l from rfl, List.length_append, low_length, bits_length l, List.length_cons]; omega
theorem has_stream {l : List Nat} (hl : ∀ b ∈ l, b < 256) {k : Nat} {bs : List Bool} (hk : k ≤ l.length) :
    bs <+: bits (l.drop k) ↔ Has (Huff.stream l) (8 * k) bs ∧ 8 * k + bs.length ≤ 8 * l.length := by
  have g (i : Nat) : (bits (l.drop k)).getD i false = (Huff.stream l).testBit (8 * k + i) := by
    rw [bits_get, Huff.stream_bit hl, show (8 * k + i) / 8 = k + i / 8 by omega, show (8 * k + i) % 8 = i % 8 by omega]
    simp [List.getD_eq_getElem?_getD]
  have hb : (bits (l.drop k)).length = 8 * (l.length - k) := by rw [bits_length, List.length_drop]
  constructor
  · intro h
    have := h.length_le
    refine ⟨fun i hi => ?_, by omega⟩
    rw [← g, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    obtain ⟨t, ht⟩ := h
    rw [← ht, List.getElem?_append_left hi]
  · rintro ⟨h1, h2⟩
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by rw [List.length_take]; omega) fun i hi _ => ?_
    have a := h1 i hi
    rw [← g, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at a
    rw [List.getElem_take]; exact a.symm
/-- A table, as a reader sees it. -/
theorem probabilities_iff {l : List Nat} (hl : ∀ b ∈ l, b < 256) {k : Nat} (hk : k ≤ l.length) {c : List Int} {used : Nat} :
    Probabilities (l.drop k) L c used ↔ (5 ≤ L ∧ L ≤ 9) ∧ Huff.stream l / 2 ^ (8 * k) % 16 = L - 5 ∧
      ∃ e, Rest (Huff.stream l) (2 ^ L + 1) (8 * k + 4) c e ∧ e ≤ 8 * l.length ∧ used = (e - 8 * k + 7) / 8 := by
  constructor
  · rintro ⟨h, bs, h1, h2, h3⟩
    obtain ⟨a, b⟩ := (has_stream hl hk).1 h2
    obtain ⟨a1, a2⟩ := has_append.1 a
    have := has_low.1 a1
    rw [List.length_append, low_length] at b
    rw [low_length] at a2
    exact ⟨h, by omega, _, ⟨bs, h1, a2, rfl⟩, by omega, by omega⟩
  · rintro ⟨h, h1, _, ⟨bs, h2, h3, rfl⟩, h4, h5⟩
    refine ⟨h, bs, h2, (has_stream hl hk).2 ⟨has_append.2 ⟨has_low.2 (by omega), by rw [low_length]; exact h3⟩, by rw [List.length_append, low_length]; omega⟩, by omega⟩

variable {l : List Nat} {k log codes : Nat}
theorem Follows.read (hl : ∀ b ∈ l, b < 256) (hk : k ≤ l.length) (h : Follows (Huff.stream l) (8 * l.length - 8) L (8 * k + 4) a 1 p false) (h5 : 5 ≤ L ∧ L ≤ 9)
    (hL : Huff.stream l / 2 ^ (8 * k) % 16 = L - 5) (hp : 8 * k + 4 ≤ p) {used : Nat} (hu : used = (p - 8 * k + 7) / 8) : Read (l.drop k) L a used := by
  subst hu
  refine ⟨fun L' c used' h' hl' => ?_, fun hl' => ?_⟩
  · obtain ⟨a1, a2, e, a3, a4, rfl⟩ := (probabilities_iff hl hk).1 h'
    rw [List.length_drop] at hl'
    obtain rfl : L' = L := by omega
    obtain ⟨rfl, rfl⟩ := (h.done (by omega)).1 a3
    exact ⟨rfl, rfl, rfl⟩
  · rw [List.length_drop] at hl'
    exact (probabilities_iff hl hk).2 ⟨h5, hL, p, (h.done (by omega)).2 ⟨rfl, rfl⟩, by omega, rfl⟩
theorem Follows.no (hl : ∀ b ∈ l, b < 256) (hk : k ≤ l.length) {prev : Bool} (h : Follows (Huff.stream l) (8 * l.length - 8) L (8 * k + 4) a most p prev)
    (h5 : 5 ≤ L) (hL : Huff.stream l / 2 ^ (8 * k) % 16 = L - 5) (bad : codes < a.length ∨ (codes ≤ a.length ∧ 1 < most) ∨ (most = 1 ∧ prev = false ∧ 8 * l.length < p + 8)) :
    No (l.drop k) log codes := by
  intro L' c used' h' hl' ⟨_, hc⟩
  obtain ⟨a1, a2, e, a3, a4, rfl⟩ := (probabilities_iff hl hk).1 h'
  rw [List.length_drop] at hl'
  obtain rfl : L' = L := by omega
  rcases bad with b | ⟨b, b'⟩ | ⟨rfl, rfl, b⟩
  · have := h.long (by omega) a3; omega
  · have := h.longer b' (by omega) a3; omega
  · have := a3.le
    obtain ⟨-, rfl⟩ := (h.done (by omega)).1 a3; omega
/-- The first 4 bits say that the table is too large. -/
theorem no_log (hl : ∀ b ∈ l, b < 256) (hk : k ≤ l.length) (h : Huff.stream l / 2 ^ (8 * k) % 16 + 5 > log) : No (l.drop k) log codes := by
  intro L' c used' h' hl' ⟨q, _⟩
  obtain ⟨a1, a2, -⟩ := (probabilities_iff hl hk).1 h'
  omega

/-! ## A copy of the input with more bytes behind it -/
theorem Probabilities.more {inp z : List Nat} {L used : Nat} {c : List Int} (h : Probabilities inp L c used) : Probabilities (inp ++ z) L c used := by
  obtain ⟨h1, bs, h2, h3, h4⟩ := h
  exact ⟨h1, bs, h2, h3.trans (by unfold bits; rw [List.flatMap_append]; exact List.prefix_append _ _), h4⟩
theorem Probabilities.less {inp z : List Nat} {L used : Nat} {c : List Int} (h : Probabilities (inp ++ z) L c used) (hu : used ≤ inp.length) : Probabilities inp L c used := by
  obtain ⟨h1, bs, h2, h3, h4⟩ := h
  refine ⟨h1, bs, h2, List.prefix_of_prefix_length_le h3 (by unfold bits; rw [List.flatMap_append]; exact List.prefix_append _ _) ?_, h4⟩
  rw [bits_length, List.length_append, low_length]; omega
theorem No.less {inp z : List Nat} (h : No (inp ++ z) log codes) : No inp log codes := fun L c used hp hu => h L c used hp.more (by rw [List.length_append]; omega)
theorem Read.less {inp z : List Nat} {c : List Int} {used : Nat} (h : Read (inp ++ z) log c used) (hu : used ≤ inp.length) : Read inp log c used :=
  ⟨fun L c' used' hp hl => h.1 L c' used' hp.more (by rw [List.length_append]; omega), fun hl => (h.2 (by rw [List.length_append]; omega)).less hu⟩
/-- The table of the copy goes past the input. -/
theorem Read.past {inp z : List Nat} {c : List Int} {used : Nat} (h : Read (inp ++ z) log c used) (hu : inp.length < used) {log' codes : Nat} : No inp log' codes := fun L c' used' hp hl _ => by
  have := (h.1 L c' used' hp.more (by rw [List.length_append]; omega)).2.2; omega
/-- The input has no table of these sizes with two codes or more. fse refuses those with one code, which have no weights. -/
def Few (inp : List Nat) (log codes : Nat) : Prop := ∀ L c used, Probabilities inp L c used → used < inp.length → ¬ (L ≤ log ∧ 2 ≤ c.length ∧ c.length ≤ codes)
theorem No.few {inp : List Nat} (h : No inp log codes) : Few inp log codes := fun L c used hp hu q => h L c used hp hu ⟨q.1, q.2.2⟩
theorem Read.few {inp : List Nat} {c : List Int} {used L : Nat} (h : Read inp L c used) (h1 : c.length ≤ 1) : Few inp log codes := fun L c' used' hp hu q => by
  obtain ⟨-, rfl, -⟩ := h.1 L c' used' hp hu; omega
end Zstd.Input
