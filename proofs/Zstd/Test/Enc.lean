import Zstd.Enc.Inverse
import Zstd.Test.Fse
/-! The encoding tables that Go's `initPredefined` makes for the format's three predefined distributions, as a Go test printed them: `deltaNbBits` and `deltaFindState` by code,
and the next states. The RFC's decoding tables, those of `Test/Fse.lean`, undo them for every code in every state. So `TCB/Enc.lean` reads Go's tables as Go means them, and
`read_seqs` is not about nothing. -/
namespace Zstd.Enc
open Zstd.Fse (literalLengths matchLengths offsets literalLengthsTable matchLengthsTable offsetsTable)
def goTable (tt : List (Nat × Int)) (next : List Nat) : Table := ⟨fun c => (tt.getD c (0, 0)).1, fun c => (tt.getD c (0, 0)).2, id, fun i => next.getD i 0⟩
/-- The RFC's table. A cell has the number of its code as extra bits and as base, which tells it from the cells of other codes. -/
def rfc (t : List (Nat × Nat × Nat)) (u : Nat) : Seq.Cell := let (c, b, n) := t.getD u (0, 0, 0); ⟨b, n, c, c⟩
def undone (L : Nat) (c : List Int) (r : List (Nat × Nat × Nat)) (tt : List (Nat × Int)) (next : List Nat) : Bool :=
  let T := goTable tt next
  tt.length = c.length ∧ next.length = 2 ^ L ∧ (List.range c.length).all fun k => (List.range (2 ^ L)).all fun i =>
    let s := 2 ^ L + i; let t := T.step s k; let d := rfc r (t - 2 ^ L)
    (2 ^ L ≤ t ∧ t - 2 ^ L < 2 ^ L) ∧ 0 ≤ T.place s k ∧ d.bits = T.out s k ∧ d.next + s % 2 ^ T.out s k = i ∧ d.extra = k ∧ d.base = k
theorem undoes {L : Nat} {c : List Int} {r : List (Nat × Nat × Nat)} {tt : List (Nat × Int)} {next : List Nat} (h : undone L c r tt next = true) {k : Nat} (hk : k < c.length) :
    Undoes (goTable tt next) (rfc r) id (2 ^ L) (fun s => 2 ^ L ≤ s ∧ s - 2 ^ L < 2 ^ L) k := by
  intro s ⟨a, b⟩
  simp only [undone, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨u, -, v, w, x, y⟩ := h.2.2 k hk _ b
  rw [Nat.add_sub_cancel' a] at u v w x y
  exact ⟨u, v, w, x, y⟩
example : undone 6 literalLengths literalLengthsTable
 [(327552, -4), (327584, 1), (393088, 5), (393088, 7), (393088, 9), (393088, 11), (393088, 13), (393088, 15), (393088, 17), (393088, 19), (393088, 21), (393088, 23),
  (393088, 25), (393152, 28), (393152, 29), (393152, 30), (393088, 30), (393088, 32), (393088, 34), (393088, 36), (393088, 38), (393088, 40), (393088, 42), (393088, 44),
  (393088, 46), (327584, 47), (393088, 51), (393152, 54), (393152, 55), (393152, 56), (393152, 57), (393152, 58), (393152, 59), (393152, 60), (393152, 61), (393152, 62)]
 [64, 65, 86, 107, 66, 87, 108, 88, 109, 67, 110, 68, 89, 90, 111, 69, 112, 70, 91, 92, 113, 71, 114, 72, 93, 94, 115, 73, 116, 95, 74, 117, 75, 96, 97, 118, 76, 119, 77,
  98, 99, 120, 78, 121, 79, 100, 101, 122, 80, 123, 81, 102, 103, 82, 104, 83, 105, 84, 106, 85, 127, 126, 125, 124] = true := by decide +kernel
example : undone 5 offsets offsetsTable
 [(327648, -1), (327648, 0), (327648, 1), (327648, 2), (327648, 3), (327648, 4), (327616, 4), (327616, 6), (327616, 8), (327648, 11), (327648, 12), (327648, 13),
  (327648, 14), (327648, 15), (327648, 16), (327648, 17), (327648, 18), (327648, 19), (327648, 20), (327648, 21), (327648, 22), (327648, 23), (327648, 24), (327648, 25),
  (327648, 26), (327648, 27), (327648, 28), (327648, 29), (327648, 30)]
 [32, 55, 46, 37, 51, 42, 33, 56, 38, 47, 43, 52, 34, 57, 48, 39, 53, 44, 35, 58, 49, 40, 54, 45, 36, 50, 41, 63, 62, 61, 60, 59] = true := by decide +kernel
example : undone 6 matchLengths matchLengthsTable
 [(393152, -1), (327552, -3), (327584, 2), (393088, 6), (393088, 8), (393088, 10), (393088, 12), (393088, 14), (393088, 16), (393152, 19), (393152, 20), (393152, 21),
  (393152, 22), (393152, 23), (393152, 24), (393152, 25), (393152, 26), (393152, 27), (393152, 28), (393152, 29), (393152, 30), (393152, 31), (393152, 32), (393152, 33),
  (393152, 34), (393152, 35), (393152, 36), (393152, 37), (393152, 38), (393152, 39), (393152, 40), (393152, 41), (393152, 42), (393152, 43), (393152, 44), (393152, 45),
  (393152, 46), (393152, 47), (393152, 48), (393152, 49), (393152, 50), (393152, 51), (393152, 52), (393152, 53), (393152, 54), (393152, 55), (393152, 56), (393152, 57),
  (393152, 58), (393152, 59), (393152, 60), (393152, 61), (393152, 62)]
 [64, 65, 86, 107, 108, 66, 87, 109, 67, 88, 89, 110, 68, 111, 69, 90, 91, 112, 70, 113, 92, 71, 114, 93, 72, 115, 94, 73, 116, 95, 74, 117, 96, 75, 118, 97, 76, 119, 98,
  77, 120, 99, 78, 100, 79, 101, 80, 102, 81, 103, 82, 104, 83, 105, 84, 106, 85, 127, 126, 125, 124, 123, 122, 121] = true := by decide +kernel
end Zstd.Enc
