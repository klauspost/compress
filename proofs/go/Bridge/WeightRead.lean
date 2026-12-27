import Bridge.WeightTake
import Bridge.StreamFacts
/-! A table and the stream behind it, as `fse.Decompress` reads them, are the compressed weights of `InputSpec`; and if it returns an error, there are none. -/
namespace Zstd.Input
open Zstd.Fse
theorem Numbers.sum {most : Nat} {c : List Int} {bs : List Bool} (h : Numbers most c bs) : (c.map cells).sum + 1 = most ∧ ∀ p ∈ c, -1 ≤ p := by
  induction h with
  | done => simp
  | @count most p c bs h1 h2 h3 h4 _ ih =>
    have : cells p < most := by unfold cells; split <;> omega
    refine ⟨by rw [List.map_cons, List.sum_cons]; omega, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h3
    · exact ih.2 q hq
  | @zeros most z c bs h1 _ ih =>
    have e : ((List.replicate z (0 : Int)).map cells).sum = 0 := by rw [List.map_replicate, show cells 0 = 0 from rfl]; simp
    refine ⟨by rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, e, show cells 0 = 0 from rfl]; omega, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · decide
    · rcases List.mem_append.1 hq with hq | hq
      · rw [(List.mem_replicate.1 hq).2]; decide
      · exact ih.2 q hq
theorem Probabilities.valid {inp : List Nat} {L used : Nat} {c : List Int} (h : Probabilities inp L c used) : Valid L c := by
  obtain ⟨a, bs, n, -⟩ := h
  exact ⟨a, n.sum.2, by have := n.sum.1; omega⟩
theorem number_least {most v : Nat} : width most - 1 ≤ (number most v).length := by unfold number width; dsimp only; split <;> (try split) <;> rw [low_length] <;> omega
theorem Probabilities.two {inp : List Nat} {L used : Nat} {c : List Int} (h : Probabilities inp L c used) : 2 ≤ used := by
  obtain ⟨a, bs, n, -, rfl⟩ := h
  have p : 2 ^ 5 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) a.1
  have w : 5 ≤ (2 ^ L + 1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
  suffices 5 ≤ bs.length by omega
  generalize e : 2 ^ L + 1 = most at n w
  cases n with
  | done => omega
  | count => have := number_least (most := most) (v := (‹Int› + 1).toNat); unfold width at this; rw [List.length_append]; omega
  | zeros => have := number_least (most := most) (v := 1); unfold width at this; rw [List.length_append]; omega
variable {inp ws : List Nat} {L n used : Nat} {c : List Int}
/-- What compressed weights are, for an input that has nothing else. -/
theorem weights_iff (hl : inp.length < 128) : Weights inp.length inp ws used ↔ used = inp.length ∧ ws.length ≤ 255 ∧ ∃ L c n, L ≤ 6 ∧ c.length ≤ 256 ∧ Probabilities inp L c n ∧ n < inp.length ∧ Decoded L c (inp.drop n) ws := by
  constructor
  · intro h
    cases h with
    | direct a => omega
    | @fse L c n _ a b l k p g1 g2 t =>
      rw [List.take_length] at p g1 g2 t
      have r := (turns_length t).2
      refine ⟨rfl, r, L, c, n, l, k, p, ?_, g1, g2, turns_room t (Nat.le_refl _)⟩
      refine Nat.lt_of_not_le fun q => g1 ?_
      rw [List.drop_eq_nil_of_le q]; rfl
  · rintro ⟨rfl, r, L, c, n, l, k, p, _, g1, g2, t⟩
    refine .fse hl (Nat.le_refl _) l k (by rw [List.take_length]; exact p) (by rw [List.take_length]; exact g1) (by rw [List.take_length]; exact g2) ?_
    rw [List.take_length]
    exact turns_room t r
theorem weights_read (hl : inp.length < 128) (h : Read inp L c n) (l : L ≤ 6) (k : c.length ≤ 256) (d : Decoded L c (inp.drop n) ws) (r : ws.length ≤ 255) : Weights inp.length inp ws inp.length := by
  have q : n < inp.length := Nat.lt_of_not_le fun q => d.1 (by rw [List.drop_eq_nil_of_le q]; rfl)
  exact (weights_iff hl).2 ⟨rfl, r, L, c, n, l, k, h.2 q, q, d⟩
theorem weights_none (hl : inp.length < 128) (h : Read inp L c n) (d : ∀ ws : List Nat, ws.length ≤ 255 → ¬ Decoded L c (inp.drop n) ws) : ¬ Weights inp.length inp ws used := fun w => by
  obtain ⟨-, r, L', c', n', -, -, p, q, d'⟩ := (weights_iff hl).1 w
  obtain ⟨rfl, rfl, rfl⟩ := h.1 L' c' n' p q
  exact d ws r d'
/-- There is one list of weights at most. -/
theorem weights_sole (hl : inp.length < 128) (h : Read inp L c n) (l : L ≤ 6) (k : c.length ≤ 256) (d : Decoded L c (inp.drop n) ws) (r : ws.length ≤ 255) : Sole inp.length inp ws := by
  refine ⟨weights_read hl h l k d r, fun ws' used w => ?_⟩
  obtain ⟨-, r', L', c', n', -, -, p, q, d'⟩ := (weights_iff hl).1 w
  obtain ⟨rfl, rfl, rfl⟩ := h.1 L' c' n' p q
  have a := turns_room d.2.2 r
  have b := turns_room d'.2.2 r'
  exact Option.some.inj (b.symm.trans a)
/-- One symbol that has all cells: no state ever needs a bit, so the list has no end. -/
theorem sole_none (v : Valid L c) {i : Nat} (hi : i < c.length) (h : cells (c.getD i 0) = 2 ^ L) {l : List Nat} : ¬ Decoded L c l ws := fun d => by
  have := alone_none v hi h (room := ws.length) (bs := (backward l).drop (2 * L)) (value_lt (n := L) (bs := backward l)) (value_lt (n := L) (bs := (backward l).drop L))
  have e := d.2.2; unfold whole at e; rw [this] at e; cases e
theorem few_none (hl : inp.length < 128) (h : Few inp 6 256) : ¬ Weights inp.length inp ws used := fun w => by
  obtain ⟨-, r, L, c, n, l, k, p, q, d⟩ := (weights_iff hl).1 w
  have v := p.valid
  have one : c.length ≤ 1 := by have := h L c n p q; omega
  have s := v.sum
  match c, one with
  | [], _ => have := Nat.two_pow_pos L; simp at s; omega
  | [x], _ => exact sole_none v (i := 0) (by simp) (by simpa using s) d
theorem short_weights (hb : ∀ b ∈ inp, b < 256) (hs : inp.length < 4) : ¬ Weights inp.length inp ws used := fun w => by
  obtain ⟨-, r, L, c, n, l, k, p, q, d⟩ := (weights_iff (by omega)).1 w
  have a := p.two
  have b := d.2.1
  have h5 := p.1.1
  have h0 : (inp.drop n).getLastD 0 ≠ 0 := by rw [← last_getD]; exact d.1
  rw [backward_eq (fun x hx => hb x (List.mem_of_mem_drop hx)) h0, below_length] at b
  have := (Huff.start_le (fun x hx => hb x (List.mem_of_mem_drop hx)) h0).1
  rw [List.length_drop] at this
  omega
end Zstd.Input
