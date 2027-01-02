import Bridge.WeightInput
import TCB.Written
import Bridge.WeightRead
/-! What the encoder may write is read back as the numbers that it was made from, and as no others. -/
namespace Zstd.Input
theorem rest_most {N most p e : Nat} {c : List Int} (h : Rest N most p c e) : 1 ≤ most := by
  obtain ⟨_, n, -, -⟩ := h; cases n <;> omega
theorem More.most {N most p e : Nat} {c : List Int} (h : More N most p c e) : 1 ≤ most := by
  obtain ⟨_, _, _, -, n, -, -⟩ := h; cases n <;> omega
theorem size_pos {most x : Nat} (h : 1 < most) : 1 ≤ size most x := by
  have := width_of (most := most) (by omega)
  have : 2 ≤ width most := by unfold width; have : 1 ≤ most.log2 := (Nat.le_log2 (by omega)).2 (by omega); omega
  have := (size_le (most := most) (x := x)).1; omega
/-- The bits from `p` on are the rest of one table only. -/
theorem rest_one {N P : Nat} : ∀ k,
    (∀ {most p c c' e e'}, P ≤ p + k → e ≤ P → e' ≤ P → Rest N most p c e → Rest N most p c' e' → c = c' ∧ e = e') ∧
    (∀ {most p c c' e e'}, P ≤ p + k → e ≤ P → e' ≤ P → More N most p c e → More N most p c' e' → c = c' ∧ e = e') := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun {most p c c' e e'} hk he he' h h' => ?_, fun hk he he' h h' => by have := h.le; omega⟩
    rcases Nat.lt_or_ge 1 most with q | q
    · obtain ⟨d, rfl, hd⟩ := (Rest.step (P := P) (w := N / 2 ^ p) q he (fun _ _ _ => rfl)).1 h
      have := size_pos (x := N / 2 ^ p % 2 ^ width most) q
      split at hd
      · have := hd.le; omega
      · have := hd.le; omega
    · obtain rfl : most = 1 := Nat.le_antisymm q (rest_most h)
      obtain ⟨rfl, rfl⟩ := Rest.done.1 h; obtain ⟨rfl, rfl⟩ := Rest.done.1 h'; exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨fun {most p c c' e e'} hk he he' h h' => ?_, fun {most p c c' e e'} hk he he' h h' => ?_⟩
    · rcases Nat.lt_or_ge 1 most with q | q
      · obtain ⟨d, rfl, hd⟩ := (Rest.step (P := P) (w := N / 2 ^ p) q he (fun _ _ _ => rfl)).1 h
        obtain ⟨d', rfl, hd'⟩ := (Rest.step (P := P) (w := N / 2 ^ p) q he' (fun _ _ _ => rfl)).1 h'
        have := size_pos (x := N / 2 ^ p % 2 ^ width most) q
        split at hd
        · rw [ite_eq_left ‹_›] at hd'
          obtain ⟨rfl, rfl⟩ := ih.2 (by omega) he he' hd hd'; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right ‹_›] at hd'
          obtain ⟨rfl, rfl⟩ := ih.1 (by omega) he he' hd hd'; exact ⟨rfl, rfl⟩
      · obtain rfl : most = 1 := Nat.le_antisymm q (rest_most h)
        obtain ⟨rfl, rfl⟩ := Rest.done.1 h; obtain ⟨rfl, rfl⟩ := Rest.done.1 h'; exact ⟨rfl, rfl⟩
    · by_cases q : N / 2 ^ p % 4 = 3
      · obtain ⟨d, rfl, hd⟩ := (More.three (P := P) (w := N / 2 ^ p) he (fun _ => rfl) q).1 h
        obtain ⟨d', rfl, hd'⟩ := (More.three (P := P) (w := N / 2 ^ p) he' (fun _ => rfl) q).1 h'
        obtain ⟨rfl, rfl⟩ := ih.2 (by omega) he he' hd hd'; exact ⟨rfl, rfl⟩
      · obtain ⟨d, rfl, hd⟩ := (More.last (P := P) (w := N / 2 ^ p) he (fun _ => rfl) q).1 h
        obtain ⟨d', rfl, hd'⟩ := (More.last (P := P) (w := N / 2 ^ p) he' (fun _ => rfl) q).1 h'
        obtain ⟨rfl, rfl⟩ := ih.1 (by omega) he he' hd hd'; exact ⟨rfl, rfl⟩
/-- An input begins with one table at most. -/
theorem Probabilities.one {inp : List Nat} (hb : ∀ b ∈ inp, b < 256) {L L' : Nat} {c c' : List Int} {n n' : Nat} (h : Probabilities inp L c n) (h' : Probabilities inp L' c' n') : L = L' ∧ c = c' ∧ n = n' := by
  have g := (probabilities_iff (l := inp) hb (k := 0) (Nat.zero_le _)).1 (by simpa using h)
  have g' := (probabilities_iff (l := inp) hb (k := 0) (Nat.zero_le _)).1 (by simpa using h')
  obtain ⟨a, b, e, r, he, rfl⟩ := g
  obtain ⟨a', b', e', r', he', rfl⟩ := g'
  obtain rfl : L = L' := by omega
  obtain ⟨rfl, rfl⟩ := (rest_one (N := Huff.stream inp) (P := 8 * inp.length) (8 * inp.length)).1 (by omega) he he' r r'
  exact ⟨rfl, rfl, rfl⟩
/-- There is one list of weights at most. -/
theorem weights_one {h : Nat} {tl ws ws' : List Nat} {n n' : Nat} (hb : h < 128 → ∀ b ∈ tl.take h, b < 256) (w : Weights h tl ws n) (w' : Weights h tl ws' n') : ws = ws' ∧ n = n' := by
  cases w with
  | direct a b =>
    cases w' with
    | direct a' b' => exact ⟨rfl, rfl⟩
    | fse a' => omega
  | fse a b l k p g t r =>
    cases w' with
    | direct a' b' => omega
    | fse a' b' l' k' p' g' t' r' =>
      obtain ⟨rfl, rfl, rfl⟩ := Probabilities.one (hb a) p p'
      exact ⟨Option.some.inj (r.symm.trans r'), rfl⟩
end Zstd.Input
namespace Zstd.Written
open Zstd.Input Zstd.Huff
open Zstd.Fse (Cell cell)
theorem pairs_length : ∀ ws : List Nat, (pairs ws).length = (ws.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairs]
  | a :: b :: ws => by simp only [pairs, List.length_cons, pairs_length ws]; omega
theorem pairs_halves : ∀ ws : List Nat, (∀ w ∈ ws, w < 16) → ((pairs ws).flatMap fun b => [b / 16, b % 16]).take ws.length = ws
  | [], _ => rfl
  | [a], h => by simp [pairs]
  | a :: b :: ws, h => by
    have hb : b < 16 := h b (by simp)
    have e := pairs_halves ws fun w hw => h w (by simp [hw])
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, List.take_succ_cons, e]
    rw [show (16 * a + b) / 16 = a by omega, show (16 * a + b) % 16 = b by omega]
theorem Exact.two {t : Nat → Cell} {s o : Nat} {bs : List Bool} {ws : List Nat} (h : Exact t s o bs ws) : 2 ≤ ws.length := by
  induction h with
  | last _ => simp
  | next _ _ ih => simp only [List.length_cons]; omega
theorem Exact.turns {t : Nat → Cell} {s o : Nat} {bs : List Bool} {ws : List Nat} (h : Exact t s o bs ws) : ∀ room, ws.length ≤ room → Zstd.Input.turns t s o bs room = some ws := by
  induction h with
  | last p =>
    intro room hr
    obtain ⟨r, rfl⟩ : ∃ r, room = r + 2 := ⟨room - 2, by simp only [List.length_cons, List.length_nil] at hr; omega⟩
    simp only [Zstd.Input.turns, List.length_nil, p, ite_true]
  | next p e ih =>
    intro room hr
    have := e.two
    simp only [List.length_cons] at hr
    obtain ⟨r, rfl⟩ : ∃ r, room = r + 2 := ⟨room - 2, by omega⟩
    simp only [Zstd.Input.turns]
    rw [ite_eq_right (by omega), ih (r + 1) (by omega)]; rfl
/-- What may be written can be read, whatever comes behind it. -/
theorem Header.weights {h : Nat} {tl ws : List Nat} (rest : List Nat) (w : Header (h :: tl) ws) : Weights h (tl ++ rest) ws tl.length := by
  cases w with
  | direct a b c =>
    have l := pairs_length ws
    have e := pairs_halves ws fun w hw => Nat.lt_of_le_of_lt (c w hw) (by omega)
    have d := Weights.direct (h := 127 + ws.length) (inp := pairs ws ++ rest) (by omega) (by rw [List.length_append]; omega)
    have s : ws.length ≤ ((pairs ws).flatMap fun b => [b / 16, b % 16]).length := by have := congrArg List.length e; rw [List.length_take] at this; omega
    rw [show 127 + ws.length - 127 = ws.length by omega, List.flatMap_append, List.take_append_of_le_length s, e, ← l] at d; exact d
  | fse a b c d e f g p q r =>
    have t : (tl ++ rest).take tl.length = tl := List.take_left
    exact Weights.fse a (by rw [List.length_append]; omega) e (Nat.le_trans f (by decide)) (by rw [t]; exact p) (by rw [t]; exact q) (by rw [t]; exact r.1) (by rw [t]; exact r.2.turns 255 c)
theorem Header.bytes {h : Nat} {tl ws : List Nat} {rest : List Nat} (w : Header (h :: tl) ws) (hh : h < 128) : ∀ b ∈ (tl ++ rest).take h, b < 256 := by
  cases w with
  | direct a => omega
  | fse a b => rw [List.take_left]; exact b
theorem codes_last {ws : List Nat} {x y : Nat} (a : Codes (ws ++ [x])) (b : Codes (ws ++ [y])) : x = y := by
  obtain ⟨L, _, _, x1, xL, _, e, _⟩ := a.sum
  obtain ⟨M, _, _, y1, yM, _, e', _⟩ := b.sum
  have key : ∀ {L M x y S : Nat}, 1 ≤ x → x ≤ L → 1 ≤ y → y ≤ M → S + 2 ^ (x - 1) = 2 ^ L → S + 2 ^ (y - 1) = 2 ^ M → ¬ L < M := by
    intro L M x y S x1 xL y1 yM e e' lt
    have a : 2 ^ (y - 1) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have b : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← Nat.pow_succ', show (M - 1).succ = M by omega]
    have c : 2 ^ L ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.two_pow_pos (x - 1)
    omega
  obtain rfl : L = M := by have := key x1 xL y1 yM e e'; have := key y1 yM x1 xL e' e; omega
  have : x - 1 = y - 1 := (Nat.pow_right_inj (by decide : 1 < 2)).1 (by omega)
  omega
theorem acc_le {R : Nat → Nat} {a : Nat} : ∀ {b}, a ≤ b → acc R a ≤ acc R b
  | 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with q | q
    · exact Nat.le_trans (acc_le (Nat.le_of_lt_succ q)) (Nat.le_add_right _ _)
    · rw [Nat.le_antisymm h q]; exact Nat.le_refl _
theorem acc_more {ws : List Nat} {a : Nat} (h : ∀ w ∈ ws, w ≤ a) : ∀ {b}, a ≤ b → acc (cnt ws) b = acc (cnt ws) a
  | 0, q => by rw [Nat.le_zero.1 q]
  | b + 1, q => by
    rcases Nat.lt_or_ge a (b + 1) with p | p
    · have : ws.count (b + 1) = 0 := List.count_eq_zero.2 fun m => by have := h _ m; omega
      show acc (cnt ws) b + ws.count (b + 1) * 2 ^ b = _
      rw [this, Nat.zero_mul, Nat.add_zero]; exact acc_more h (Nat.le_of_lt_succ p)
    · rw [Nat.le_antisymm q p]
/-- Weights fit one table log. -/
theorem whole_log {L L' : Nat} {ws : List Nat} (h : Whole L ws) (h' : Whole L' ws) : L' = L := by
  have e : 2 ^ L' = 2 ^ L := by
    rw [← h.sum, ← h'.sum]
    rcases Nat.le_total L L' with q | q
    · exact acc_more h.low q
    · exact (acc_more h'.low q).symm
  exact (Nat.pow_right_inj (by decide)).1 e
theorem weights_back {L : Nat} {ws : List Nat} (h : ∀ w ∈ ws, w ≤ L) : (ws.map (length L)).map (weight L) = ws := by
  rw [List.map_map]
  refine (List.map_congr_left fun w hw => ?_).trans (List.map_id _)
  have := h w hw
  simp only [Function.comp_apply, length, weight, id]
  split
  · next z => simp [z]
  · rw [ite_eq_right (by omega)]; omega
theorem lengths_back {L : Nat} {lens : List Nat} (h : ∀ l ∈ lens, l ≤ L) : (lens.map (weight L)).map (length L) = lens := by
  rw [List.map_map]
  refine (List.map_congr_left fun l hl => ?_).trans (List.map_id lens)
  have := h l hl
  show length L (weight L l) = l
  unfold length weight; split <;> split <;> omega
theorem readBack : ReadBack := by
  rintro dst new lens rest L ⟨h2, h256, hL, hm, hl, hw⟩ ⟨hdr, rfl, H⟩
  have ne : lens ≠ [] := by rintro rfl; simp at h2
  have split : lens.map (weight L) = lens.dropLast.map (weight L) ++ [weight L (lens.getLast ne)] := by
    conv => lhs; rw [← List.dropLast_concat_getLast ne]
    rw [List.map_append]; rfl
  have L1 := hw.log.1
  have last : weight L (lens.getLast ne) ≠ 0 := by
    rw [List.getLast?_eq_some_getLast ne] at hl
    have := hL _ (List.getLast_mem ne)
    simp only [Option.getD_some] at hl
    unfold weight; rw [ite_eq_right hl]; omega
  have codes : Codes (lens.map (weight L)) := by
    refine ⟨L, hw, List.mem_map.2 ⟨L, hm, by unfold weight; rw [ite_eq_right (by omega)]; omega⟩, ?_⟩
    rw [split, List.getLast?_concat]; exact last
  cases hdr with
  | nil => cases H
  | cons h tl =>
    refine ⟨h :: tl, lens.map (weight L), rfl, ⟨h, tl ++ rest, tl.length, rfl, codes, ?_, by rw [List.drop_left]⟩, hw, lengths_back hL, ?_, fun L' w => whole_log hw w⟩
    · rw [split, List.dropLast_concat]; exact H.weights rest
    · rintro ws' rest' ⟨h', tl', used, e, c, w, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      obtain ⟨a, rfl⟩ := weights_one (fun q => H.bytes q) (H.weights rest) w
      have ne' : ws' ≠ [] := by rintro rfl; obtain ⟨_, _, m, _⟩ := c; cases m
      have s' : ws' = ws'.dropLast ++ [ws'.getLast ne'] := (List.dropLast_concat_getLast ne').symm
      refine ⟨?_, List.drop_left⟩
      rw [s', ← a] at c ⊢
      rw [split] at codes ⊢
      rw [codes_last c codes]
end Zstd.Written
