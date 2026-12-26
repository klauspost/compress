import Bridge.WrittenTable
import Bridge.WrittenBits
import Bridge.CodeFacts
import Bridge.InputFacts
/-! The steps of fse's `writeCount`: what it has written of a table, and that its buffer has room for the 12 codes that weights have. -/
namespace Zstd.Written
open Zstd.Input Zstd.Fse
theorem low_put {N p v n : Nat} (h : N < 2 ^ p) : low (put N p v n) (p + n) = low N p ++ low v n := by
  have e : (put N p v n) / 2 ^ p % 2 ^ n = v % 2 ^ n := by
    unfold put; rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos p), Nat.div_eq_of_lt h, Nat.zero_add, Nat.mod_mod]
  have e' : (put N p v n) / 2 ^ 0 % 2 ^ p = N % 2 ^ p := by unfold put; rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right]
  have a := has_low.2 e'
  have b := has_low.2 e
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [low_length] at h1
  have t : (low (put N p v n) (p + n))[i] = (put N p v n).testBit i := by simp [low]
  rw [t]
  by_cases q : i < p
  · have := a i (by simpa using q)
    rw [Nat.zero_add] at this
    rw [this, List.getElem_append_left (by simpa using q), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using q)]; rfl
  · have := b (i - p) (by rw [low_length]; omega)
    rw [show p + (i - p) = i by omega] at this
    rw [this, List.getElem_append_right (by rw [low_length]; omega), List.getD_eq_getElem?_getD]
    simp only [low_length]
    rw [List.getElem?_eq_getElem (by rw [low_length]; omega)]; rfl

/-- The first `i` probabilities of `c` are written, and `most` is what is left to give out, plus 1. `prev`: the last one was 0, and the bits that say how many more follow are owed. -/
structure Counting (L : Nat) (c : List Int) (i most : Nat) (prev : Bool) (w : Bits) : Prop where
  ok : w.Ok
  said : ∃ bs, low w.all w.at = low (L - 5) 4 ++ bs ∧ Wrote (2 ^ L + 1) (c.take i) most bs prev
  left : most + first c i = 2 ^ L + 1
  le : i ≤ c.length
  more : prev = true → 1 < most
/-- How many bits that can be, with `a` more owed or `b` just paid: at most 7 or 6 for each code, for `L` = 6 or 5. Only one number can take `L + 1` bits,
and there is little behind it. -/
def Space (L i P most a b : Nat) : Prop :=
  (P + a ≤ 4 + (L + 1) * i + b ∨ (most ≤ 4 ∧ i ≤ 4 + b ∧ P + a ≤ 5 + (L + 1) * i + b)) ∧ (2 ^ L ≤ most → P ≤ 4 + L * i + 2 * (2 ^ L + 1 - most) + 2 * b)

variable {L i most : Nat} {c : List Int} {w w' : Bits} {prev : Bool}
theorem Counting.start (h : 5 ≤ L ∧ L ≤ 9) (e : w = ⟨L - 5, 4, []⟩) : Counting L c 0 (2 ^ L + 1) false w := by
  subst e
  refine ⟨⟨show L - 5 < 2 ^ 4 by omega, fun x h => by cases h⟩, ⟨[], ?_, by simpa using Wrote.start⟩, by simp [first_zero], Nat.zero_le _, fun h => by cases h⟩
  simp [Bits.all, Bits.at, Zstd.Huff.stream]
theorem Counting.moved (h : Counting L c i most prev w) (m : w.Moved w') : Counting L c i most prev w' := by
  obtain ⟨k, a, e⟩ := m.all h.ok
  exact ⟨k, by rw [a, e]; exact h.said, h.left, h.le, h.more⟩
theorem take_zeros {j : Nat} (h1 : i ≤ j) (h2 : j ≤ c.length) (z : ∀ k, i ≤ k → k < j → c.getD k 0 = 0) : c.take j = c.take i ++ List.replicate (j - i) 0 ∧ first c j = first c i := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            simp
  | succ j ih =>
    by_cases e : i = j + 1
    · subst e; simp
    · obtain ⟨a, b⟩ := ih (by omega) (by omega) fun k x y => z k x (by omega)
      have g := z j (by omega) (by omega)
      constructor
      · rw [List.take_succ_eq_append_getElem (by omega), a, show j + 1 - i = j - i + 1 by omega, List.replicate_succ', List.append_assoc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at g
        rw [show c[j] = 0 from g]
      · rw [first_succ (by omega), g, b]; rfl
theorem low_ones : low 3 2 = [true, true] := by decide
/-- Three zeros more, in two bits. -/
theorem Counting.three (h : Counting L c i most true w) (a : w.Added w' 3 2) (hi : i + 3 ≤ c.length) (z : ∀ k, i ≤ k → k < i + 3 → c.getD k 0 = 0) : Counting L c (i + 3) most true w' := by
  obtain ⟨k, p, e⟩ := a.all h.ok
  obtain ⟨t, f⟩ := take_zeros (by omega) hi z
  obtain ⟨bs, b1, b2⟩ := h.said
  refine ⟨k, ⟨bs ++ [true, true], ?_, ?_⟩, by rw [f]; exact h.left, hi, h.more⟩
  · rw [p, e, low_put h.ok.lt, b1, low_ones, List.append_assoc]
  · have := b2.three 1
    rw [t, show i + 3 - i = 3 * 1 by omega]; simpa using this
/-- The last of them. -/
theorem Counting.last {j : Nat} (h : Counting L c i most true w) (a : w.Added w' (j - i) 2) (h1 : i ≤ j) (h2 : j < i + 3) (hj : j ≤ c.length) (z : ∀ k, i ≤ k → k < j → c.getD k 0 = 0) :
    Counting L c j most false w' := by
  obtain ⟨k, p, e⟩ := a.all h.ok
  obtain ⟨t, f⟩ := take_zeros h1 hj z
  obtain ⟨bs, b1, b2⟩ := h.said
  refine ⟨k, ⟨bs ++ low (j - i) 2, ?_, ?_⟩, by rw [f]; exact h.left, hj, fun h => by cases h⟩
  · rw [p, e, low_put h.ok.lt, b1, List.append_assoc]
  · rw [t]; exact b2.last (by omega)
/-- One number: `x` in `n` bits, as Go makes them. -/
theorem Counting.number {k x n : Nat} {p : Int} (h : Counting L c i most false w) (v : Valid L c) (hi : i < c.length) (hp : c.getD i 0 = p) (h1 : 1 < most) (t1 : 2 ^ k ≤ most) (t2 : most < 2 * 2 ^ k)
    (a : w.Added w' x n) (hx : x = (let max := 2 * 2 ^ k - 1 - most; let u := (p + 1).toNat; if 2 ^ k ≤ u then u + max else u)) (hn : n = if x < 2 * 2 ^ k - 1 - most then k else k + 1) :
    Counting L c (i + 1) (most - cells p) (decide (p = 0)) w' := by
  subst hp
  obtain ⟨o, p, e⟩ := a.all h.ok
  obtain ⟨bs, b1, b2⟩ := h.said
  have f := first_succ hi
  have fit := v.first_fit hi
  have g := v.ge i
  have l := h.left
  have t : c.take (i + 1) = c.take i ++ [c.getD i 0] := by rw [List.take_succ_eq_append_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have lt : c.getD i 0 < most := by unfold cells at fit; split at fit <;> omega
  have nb := (number_bits t1 t2 (v := (c.getD i 0 + 1).toNat) (by omega)).1
  dsimp only at nb hx
  rw [← hx, ← hn] at nb
  have b : low w'.all w'.at = low (L - 5) 4 ++ (bs ++ Input.number most (c.getD i 0 + 1).toNat) := by rw [p, e, low_put h.ok.lt, b1, nb, List.append_assoc]
  by_cases q : c.getD i 0 = 0
  · refine ⟨o, ⟨_, b, ?_⟩, ?_, hi, fun _ => ?_⟩
    · rw [t, q, decide_eq_true rfl]; exact b2.zero h1
    · rw [f, q]; exact l
    · rw [q]; exact h1
  · refine ⟨o, ⟨_, b, ?_⟩, by omega, hi, fun h => absurd (of_decide_eq_true h) q⟩
    rw [t, decide_eq_false q]; exact b2.count h1 q g lt
/-- All probabilities are written, and the last one is not 0. -/
theorem Counting.all (h : Counting L c i 1 prev w) (v : Valid L c) (l : c.getLast?.getD 0 ≠ 0) : i = c.length := by
  by_cases e : i = c.length
  · exact e
  · have hi : i < c.length := by have := h.le; omega
    have a := h.left; have b := v.first_all
    have q := first_le (c := c) (i := c.length - 1) (by omega) (Nat.le_refl _)
    have m : first c i ≤ first c (c.length - 1) := by
      by_cases x : i = c.length - 1
      · rw [x]; exact Nat.le_refl _
      · have := first_le (c := c) (i := i) (j := c.length - 1) (by omega) (by omega); omega
    have g := v.ge (c.length - 1)
    have s : c.getLast?.getD 0 = c.getD (c.length - 1) 0 := by rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
    rw [s] at l
    unfold cells at q; split at q <;> omega
/-- There is something left, so there is another code that is not 0. -/
theorem Counting.next (h : Counting L c i most prev w) (h1 : 1 < most) (v : Valid L c) : i < c.length := by
  by_cases e : i = c.length
  · have a := h.left; have b := v.first_all; rw [e] at a; omega
  · have := h.le; omega
theorem Counting.zeros {j : Nat} (h : Counting L c i most prev w) (h1 : 1 < most) (v : Valid L c) (h2 : i ≤ j) (hj : j ≤ c.length) (z : ∀ k, i ≤ k → k < j → c.getD k 0 = 0) : j < c.length := by
  by_cases e : j = c.length
  · have a := h.left; have b := v.first_all; rw [← e, (take_zeros h2 hj z).2] at b; omega
  · omega
/-- The end: the last bits in as few bytes as they need. -/
theorem Counting.done {l : List Nat} (h : Counting L c c.length 1 false w) (v : Valid L c) (e : l = w.out ++ bytes w.c ((w.nb + 7) / 8)) : Probabilities l L c l.length ∧ ∀ x ∈ l, x < 256 := by
  obtain ⟨a1, a2, a3⟩ := h.ok.aligned e
  obtain ⟨bs, b1, b2⟩ := h.said
  rw [List.take_length] at b2
  have n : w.at = 4 + bs.length := by have := congrArg List.length b1; simpa using this
  refine ⟨⟨v.log, bs, b2.done, ?_, by rw [a3, n]⟩, a1⟩
  have := (has_stream (k := 0) (bs := low (L - 5) 4 ++ bs) a1 (Nat.zero_le _)).2 ⟨?_, ?_⟩
  · simpa using this
  · rw [← b1, a2]; exact has_low.2 (by simp)
  · rw [← b1, low_length, a3]; omega

/-! The room. -/
variable {P a b : Nat}
theorem Space.start : Space L 0 4 (2 ^ L + 1) 0 0 := ⟨Or.inl (by omega), fun _ => by omega⟩
theorem Space.three (h : Space L i P most 1 0) (hL : 5 ≤ L) : Space L (i + 3) (P + 2) most 1 0 := by
  obtain ⟨h1, h2⟩ := h
  have e : (L + 1) * (i + 3) = (L + 1) * i + 3 * (L + 1) := by rw [Nat.mul_add]; omega
  have e' : L * (i + 3) = L * i + 3 * L := by rw [Nat.mul_add]; omega
  exact ⟨Or.inl (by omega), fun x => by have := h2 x; omega⟩
theorem Space.last {j : Nat} (h : Space L i P most 1 0) (h1 : i ≤ j) : Space L j (P + 2) most 0 1 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨z, rfl⟩ : ∃ z, j = i + z := ⟨j - i, by omega⟩
  have e : (L + 1) * (i + z) = (L + 1) * i + (L + 1) * z := Nat.mul_add ..
  have e' : L * (i + z) = L * i + L * z := Nat.mul_add ..
  have e2 : (L + 1) * z = L * z + z := by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨?_, fun x => by have := h2 x; omega⟩
  by_cases y : z = 0
  · subst y; omega
  · exact Or.inl (by omega)
/-- One number of `n` bits: `x` is what Go adds, as in `Counting.number`. -/
theorem Space.number {k x n : Nat} {p : Int} (h : Space L i P most 0 b) (hL : L = 5 ∨ L = 6) (hp : b = 0 ∨ p ≠ 0) (hb : b ≤ 1) (g : -1 ≤ p) (fit : cells p < most) (top : most ≤ 2 ^ L + 1)
    (t1 : 2 ^ k ≤ most) (t2 : most < 2 * 2 ^ k)
    (hx : x = (let max := 2 * 2 ^ k - 1 - most; let u := (p + 1).toNat; if 2 ^ k ≤ u then u + max else u)) (hn : n = if x < 2 * 2 ^ k - 1 - most then k else k + 1) :
    Space L (i + 1) (P + n) (most - cells p) (if p = 0 then 1 else 0) 0 := by
  have hk : k ≤ 6 := by
    by_cases q : k ≤ 6
    · exact q
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 7 ≤ k by omega)
      rcases hL with rfl | rfl <;> omega
  have hc : cells p = if p = -1 then 1 else p.toNat := rfl
  dsimp only at hx
  unfold Space at h ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  all_goals rcases hL with rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at * <;> split at hc <;> split at hx <;> split at hn <;> split <;> omega
/-- Two bytes fit in the buffer if more than 16 bits wait, and at the end. -/
theorem Space.room {o nb n : Nat} (h : Space L i (8 * o + nb) most a b) (hL : L = 5 ∨ L = 6) (hi : i ≤ n) (hn : n ≤ 12) (hb : b ≤ 1) (h16 : 16 < nb) : o + 2 ≤ (n * L + 4 + 2) / 8 + 3 := by
  obtain ⟨h, -⟩ := h
  rcases hL with rfl | rfl <;> omega
theorem Space.room_end {o nb n : Nat} (h : Space L n (8 * o + nb) most 0 0) (hL : L = 5 ∨ L = 6) (hn : n ≤ 12) (h1 : 1 ≤ nb) : o + 2 ≤ (n * L + 4 + 2) / 8 + 3 := by
  obtain ⟨h, -⟩ := h
  rcases hL with rfl | rfl <;> omega
end Zstd.Written
