import Zstd.TCB.Fse
import Zstd.TCB.Predefined
/-! The three decoding tables of RFC 8878, Appendix A, which are "examples to crosscheck that an implementation has built its decoding
tables correctly": each cell's symbol, number of bits and base. Each printed table starts with a row for state 0 that says 0, 0, 0 and is
followed by another for state 0. We leave the first out. The probabilities are those of 3.1.1.3.2.2. -/
namespace Zstd.Fse
def same (L : Nat) (c : List Int) (t : List (Nat × Nat × Nat)) : Bool :=
  t.length = 2 ^ L ∧ (c.map cells).sum = 2 ^ L ∧ (List.range (2 ^ L)).map (cell L c) = t.map fun (s, b, o) => ⟨s, b, o⟩

def literalLengthsTable : List (Nat × Nat × Nat) :=
  [(0, 4, 0), (0, 4, 16), (1, 5, 32), (3, 5, 0), (4, 5, 0), (6, 5, 0), (7, 5, 0), (9, 5, 0), (10, 5, 0), (12, 5, 0),
  (14, 6, 0), (16, 5, 0), (18, 5, 0), (19, 5, 0), (21, 5, 0), (22, 5, 0), (24, 5, 0), (25, 5, 32), (26, 5, 0), (27, 6, 0),
  (29, 6, 0), (31, 6, 0), (0, 4, 32), (1, 4, 0), (2, 5, 0), (4, 5, 32), (5, 5, 0), (7, 5, 32), (8, 5, 0), (10, 5, 32),
  (11, 5, 0), (13, 6, 0), (16, 5, 32), (17, 5, 0), (19, 5, 32), (20, 5, 0), (22, 5, 32), (23, 5, 0), (25, 4, 0),
  (25, 4, 16), (26, 5, 32), (28, 6, 0), (30, 6, 0), (0, 4, 48), (1, 4, 16), (2, 5, 32), (3, 5, 32), (5, 5, 32), (6, 5, 32),
  (8, 5, 32), (9, 5, 32), (11, 5, 32), (12, 5, 32), (15, 6, 0), (17, 5, 32), (18, 5, 32), (20, 5, 32), (21, 5, 32),
  (23, 5, 32), (24, 5, 32), (35, 6, 0), (34, 6, 0), (33, 6, 0), (32, 6, 0)]
example : same 6 literalLengths literalLengthsTable = true := by decide +kernel
def matchLengthsTable : List (Nat × Nat × Nat) :=
  [(0, 6, 0), (1, 4, 0), (2, 5, 32), (3, 5, 0), (5, 5, 0), (6, 5, 0), (8, 5, 0), (10, 6, 0), (13, 6, 0), (16, 6, 0),
  (19, 6, 0), (22, 6, 0), (25, 6, 0), (28, 6, 0), (31, 6, 0), (33, 6, 0), (35, 6, 0), (37, 6, 0), (39, 6, 0), (41, 6, 0),
  (43, 6, 0), (45, 6, 0), (1, 4, 16), (2, 4, 0), (3, 5, 32), (4, 5, 0), (6, 5, 32), (7, 5, 0), (9, 6, 0), (12, 6, 0),
  (15, 6, 0), (18, 6, 0), (21, 6, 0), (24, 6, 0), (27, 6, 0), (30, 6, 0), (32, 6, 0), (34, 6, 0), (36, 6, 0), (38, 6, 0),
  (40, 6, 0), (42, 6, 0), (44, 6, 0), (1, 4, 32), (1, 4, 48), (2, 4, 16), (4, 5, 32), (5, 5, 32), (7, 5, 32), (8, 5, 32),
  (11, 6, 0), (14, 6, 0), (17, 6, 0), (20, 6, 0), (23, 6, 0), (26, 6, 0), (29, 6, 0), (52, 6, 0), (51, 6, 0), (50, 6, 0),
  (49, 6, 0), (48, 6, 0), (47, 6, 0), (46, 6, 0)]
example : same 6 matchLengths matchLengthsTable = true := by decide +kernel
def offsetsTable : List (Nat × Nat × Nat) :=
  [(0, 5, 0), (6, 4, 0), (9, 5, 0), (15, 5, 0), (21, 5, 0), (3, 5, 0), (7, 4, 0), (12, 5, 0), (18, 5, 0), (23, 5, 0),
  (5, 5, 0), (8, 4, 0), (14, 5, 0), (20, 5, 0), (2, 5, 0), (7, 4, 16), (11, 5, 0), (17, 5, 0), (22, 5, 0), (4, 5, 0),
  (8, 4, 16), (13, 5, 0), (19, 5, 0), (1, 5, 0), (6, 4, 16), (10, 5, 0), (16, 5, 0), (28, 5, 0), (27, 5, 0), (26, 5, 0),
  (25, 5, 0), (24, 5, 0)]
example : same 5 offsets offsetsTable = true := by decide +kernel
end Zstd.Fse
