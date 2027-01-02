import Bridge.InputFacts
import Bridge.CodeFacts
/-! What `turns` of `InputSpec` gives, step by step, and that it gives nothing if no state needs a bit. -/
namespace Zstd.Input
open Zstd.Fse
theorem value_zero (bs : List Bool) : value 0 bs = 0 := by simp [value]
theorem turns_end {t : Nat → Cell} {a b : Nat} {bs : List Bool} {room : Nat} (h : bs.length < (t a).bits) : turns t a b bs (room + 2) = some [(t a).sym, (t b).sym] := by
  rw [turns]; exact ite_eq_left h
theorem turns_step {t : Nat → Cell} {a b : Nat} {bs : List Bool} {room : Nat} (h : (t a).bits ≤ bs.length) :
    turns t a b bs (room + 2) = (turns t b ((t a).base + value (t a).bits bs) (bs.drop (t a).bits) (room + 1)).map ((t a).sym :: ·) := by
  rw [turns]; exact ite_eq_right (Nat.not_lt.2 h)
/-- States that need no bits never come to the end. -/
theorem turns_never {t : Nat → Cell} {P : Nat → Prop} (h : ∀ s, P s → (t s).bits = 0 ∧ P (t s).base) : ∀ (room a b : Nat) (bs : List Bool), P a → P b → turns t a b bs room = none
  | 0, _, _, _, _, _ | 1, _, _, _, _, _ => by simp [turns]
  | room + 2, a, b, bs, ha, hb => by
    obtain ⟨z, p⟩ := h a ha
    rw [turns_step (by omega), z, value_zero, Nat.add_zero, turns_never h (room + 1) b _ _ hb p]; rfl
/-- A list that it gives has at least two symbols, and at most `room`. -/
theorem turns_length {t : Nat → Cell} : ∀ {room a b : Nat} {bs : List Bool} {ws : List Nat}, turns t a b bs room = some ws → 2 ≤ ws.length ∧ ws.length ≤ room
  | 0, _, _, _, _, h | 1, _, _, _, _, h => by simp [turns] at h
  | room + 2, a, b, bs, ws, h => by
    by_cases c : bs.length < (t a).bits
    · rw [turns_end c] at h; cases h; simp
    · rw [turns_step (Nat.not_lt.1 c)] at h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      have := turns_length hv
      simp only [List.length_cons]; omega
/-- More room changes nothing. -/
theorem turns_room {t : Nat → Cell} : ∀ {room room' a b : Nat} {bs : List Bool} {ws : List Nat}, turns t a b bs room = some ws → ws.length ≤ room' → turns t a b bs room' = some ws
  | 0, _, _, _, _, _, h, _ | 1, _, _, _, _, _, h, _ => by simp [turns] at h
  | room + 2, room', a, b, bs, ws, h, l => by
    have two := (turns_length h).1
    obtain ⟨r, rfl⟩ : ∃ r, room' = r + 2 := ⟨room' - 2, by omega⟩
    by_cases c : bs.length < (t a).bits
    · rw [turns_end c] at h ⊢; exact h
    · rw [turns_step (Nat.not_lt.1 c)] at h ⊢
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [turns_room hv (by simp only [List.length_cons] at l; omega)]; rfl
theorem cell_num {L : Nat} {c : List Int} {u : Nat} : cell L c u = ⟨symbol (2 ^ L) c u, L - (Fse.num L c u (symbol (2 ^ L) c u)).log2, Fse.num L c u (symbol (2 ^ L) c u) * 2 ^ (L - (Fse.num L c u (symbol (2 ^ L) c u)).log2) - 2 ^ L⟩ := rfl
theorem alone_symbol {L : Nat} {c : List Int} (v : Valid L c) {i j : Nat} (hi : i < c.length) (h : cells (c.getD i 0) = 2 ^ L) (hj : j < c.length) (h1 : 1 ≤ cells (c.getD j 0)) : j = i := by
  have a := v.first_fit hi; have b := v.first_fit hj
  rcases Nat.lt_trichotomy i j with q | q | q
  · have := first_le (c := c) q (Nat.le_of_lt hj); omega
  · exact q.symm
  · have := first_le (c := c) q (Nat.le_of_lt hi); omega
/-- If one symbol has all cells, no state needs a bit. -/
theorem alone {L : Nat} {c : List Int} (v : Valid L c) {i : Nat} (hi : i < c.length) (h : cells (c.getD i 0) = 2 ^ L) {u : Nat} (hu : u < 2 ^ L) :
    (cell L c u).bits = 0 ∧ (cell L c u).base < 2 ^ L := by
  have ok := v.symbol_ok hu
  have e := alone_symbol v hi h ok.1 ok.2
  have n1 : 2 ^ L ≤ Fse.num L c u i := by unfold Fse.num; omega
  have n2 := Fse.num_le (L := L) (c := c) u i
  have l : L ≤ (Fse.num L c u i).log2 := (Nat.le_log2 (by have := Nat.two_pow_pos L; omega)).2 n1
  rw [cell_num, e]
  have z : L - (Fse.num L c u i).log2 = 0 := by omega
  refine ⟨z, ?_⟩
  show _ * 2 ^ (L - _) - _ < _
  rw [z]; omega
/-- And only then does a state lead to itself without a bit. -/
theorem alone_of {L : Nat} {c : List Int} (v : Valid L c) {u : Nat} (hu : u < 2 ^ L) (h0 : (cell L c u).bits = 0) (h : (cell L c u).base = u) :
    cells (c.getD (symbol (2 ^ L) c u) 0) = 2 ^ L := by
  have ok := v.symbol_ok hu
  have le := v.le ok.1
  rw [cell_num] at h0 h
  generalize symbol (2 ^ L) c u = i at *
  have n2 := Fse.num_le (L := L) (c := c) u i
  dsimp only at h0 h
  rw [h0] at h
  have l : L ≤ (Fse.num L c u i).log2 := by omega
  have pos : Fse.num L c u i ≠ 0 := by unfold Fse.num; omega
  have n1 := (Nat.le_log2 pos).1 l
  omega
/-- So the table of one symbol gives no weights. -/
theorem alone_none {L : Nat} {c : List Int} (v : Valid L c) {i : Nat} (hi : i < c.length) (h : cells (c.getD i 0) = 2 ^ L) {room a b : Nat} {bs : List Bool} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    turns (cell L c) a b bs room = none := turns_never (P := (· < 2 ^ L)) (fun _ hs => alone v hi h hs) room a b bs ha hb
end Zstd.Input
