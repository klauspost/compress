import Bridge.DictFacts
/-! What `loadDict` reads is a dictionary: `Dictionary` from its parts, each at its place in the input. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input Zstd.Huff
theorem prob_cut {t : List Nat} {L u : Nat} {c : List Int} (P : Probabilities t L c u) (h : u ≤ t.length) : Probabilities (t.take u) L c (t.take u).length := by
  rw [List.length_take, Nat.min_eq_left h]
  exact Probabilities.less (z := t.drop u) (by rw [List.take_append_drop]; exact P) (by rw [List.length_take]; omega)
theorem word_cut {t : List Nat} {k r : Nat} (h : le 4 r = (t.drop k).take 4) : t.drop k = le 4 r ++ t.drop (k + 4) := by
  rw [h, ← List.drop_drop, List.take_append_drop]
/-- What stands in front of what `Taken` leaves. -/
theorem taken_front {inp ws t : List Nat} (T : Taken inp ws t) : ∃ huff, inp = huff ++ t := by
  obtain ⟨h, tl, u, rfl, -, -, rfl⟩ := T
  exact ⟨h :: tl.take u, by rw [List.cons_append, List.take_append_drop]⟩
/-- What a decoder begins with. -/
def startOf (ws : List Nat) (L : Nat) (log : Part → Nat) (c : Part → List Int) (r1 r2 r3 : Nat) (content : List Nat) : At := ⟨⟨some (ws.map (length L), L), fun p => some (.fse (log p) (c p))⟩, ⟨r1, r2, r3⟩, content⟩
theorem Dictionary.of {id L r1 r2 r3 o1 o2 o3 : Nat} {bytes rest ws t : List Nat} {log : Part → Nat} {c : Part → List Int} (i0 : 0 < id) (i1 : id < 2 ^ 32) (hb : bytes = le 4 0xEC30A437 ++ le 4 id ++ rest) (T : Taken rest ws t) (W : Whole L ws)
    (hc : ∀ p, log p ≤ (if p = .off then 8 else 9) ∧ (c p).length ≤ codes p) (P1 : Probabilities t (log .off) (c .off) o1) (P2 : Probabilities (t.drop o1) (log .ml) (c .ml) o2) (P3 : Probabilities (t.drop (o1 + o2)) (log .ll) (c .ll) o3)
    (l : o1 + o2 + o3 + 12 ≤ t.length) (w1 : le 4 r1 = (t.drop (o1 + o2 + o3)).take 4) (w2 : le 4 r2 = (t.drop (o1 + o2 + o3 + 4)).take 4) (w3 : le 4 r3 = (t.drop (o1 + o2 + o3 + 8)).take 4)
    (hr : ∀ r ∈ [r1, r2, r3], 0 < r ∧ r < 2 ^ 32 ∧ r ≤ (t.drop (o1 + o2 + o3 + 12)).length) : Dictionary id bytes (startOf ws L log c r1 r2 r3 (t.drop (o1 + o2 + o3 + 12))) := by
  obtain ⟨huff, e⟩ := taken_front T
  have q1 := prob_cut P1 (by omega)
  have q2 := prob_cut P2 (by rw [List.length_drop]; omega)
  have q3 := prob_cut P3 (by rw [List.length_drop]; omega)
  have E : t.take o1 ++ (t.drop o1).take o2 ++ (t.drop (o1 + o2)).take o3 ++ le 4 r1 ++ le 4 r2 ++ le 4 r3 ++ t.drop (o1 + o2 + o3 + 12) = t := by
    simp only [List.append_assoc]
    rw [← word_cut (k := o1 + o2 + o3 + 8) w3, ← word_cut (k := o1 + o2 + o3 + 4) w2, ← word_cut w1, ← List.drop_drop (i := o3), List.take_append_drop, ← List.drop_drop (i := o2), List.take_append_drop, List.take_append_drop]
  refine ⟨ws, huff, L, fun | .off => t.take o1 | .ml => (t.drop o1).take o2 | .ll => (t.drop (o1 + o2)).take o3, log, c, i0, i1, ?_, W, rfl, fun p => ⟨(hc p).1, (hc p).2, by cases p <;> assumption, rfl⟩, hr, ?_⟩
  · show Taken (huff ++ (_ : List Nat)) ws (_ : List Nat)
    simp only [startOf]; rw [E, ← e]; exact T
  · show bytes = _ ++ _ ++ huff ++ (_ : List Nat)
    simp only [startOf]; rw [E, hb, e, List.append_assoc _ huff]
end Zstd.Written
