import Bridge.BackFacts
import Bridge.StartFacts
import Bridge.TableFacts
/-! What `fse.Decompress` makes of the stream of the weights, and where it is on the way. -/
namespace Zstd.Input
open Zstd.Fse
/-- What `turns` gives for a stream with these bits, behind the two first states. -/
def whole (L : Nat) (c : List Int) (bs : List Bool) (room : Nat) : Option (List Nat) := turns (cell L c) (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) room
/-- The stream has these weights. `Weights.fse` says so, but for at most 255. -/
def Decoded (L : Nat) (c : List Int) (l : List Nat) (ws : List Nat) : Prop :=
  l.getLast?.getD 0 ≠ 0 ∧ 2 * L ≤ (backward l).length ∧ whole L c (backward l) ws.length = some ws
/-- The weights `out` have come, the states `a` and `b` are next, and the reader is at `r`. -/
structure At (L : Nat) (c : List Int) (l out : List Nat) (a b : Nat) (r : Dec.Bits) : Prop where
  ok : r.Ok l
  used : r.used ≤ 64
  states : a < 2 ^ L ∧ b < 2 ^ L
  last : l.getLast?.getD 0 ≠ 0
  long : 2 * L ≤ (backward l).length
  turned : Turned (cell L c) (whole L c (backward l)) (Huff.stream l) out a b r.at
/-- The next `n` bits as Go gets them with two shifts: those of the stream, with 0 for the ones behind its end. -/
theorem shifts_value {l : List Nat} {r : Dec.Bits} (h : r.Ok l) {n : Nat} (h1 : 1 ≤ n) (hn : n ≤ 64) (hu : r.used ≤ 64) (e : r.used + n ≤ 64 ∨ r.cursor = 0) :
    r.value * 2 ^ r.used % 2 ^ 64 / 2 ^ (64 - n) = value n (below (Huff.stream l) r.at) := by
  by_cases c : r.used + n ≤ 64
  · have a : n ≤ r.at := by unfold Dec.Bits.at; omega
    have t := h.take c
    unfold Seq.take at t
    rw [if_pos a] at t
    rw [Dec.shifts h1 c, value_below a]; exact (Prod.ext_iff.1 (Option.some.inj t)).1.symm
  · have z : r.cursor = 0 := by omega
    have a : r.at = 64 - r.used := by unfold Dec.Bits.at; omega
    rw [a, value_short (by omega), h.value, z]
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    by_cases q : r.used ≤ i + (64 - n)
    · by_cases w : i + (64 - n) < 64
      · simp [q, w, show i - (n - (64 - r.used)) < 64 by omega, show n - (64 - r.used) ≤ i by omega, show i - (n - (64 - r.used)) < 64 - r.used by omega, show i + (64 - n) - r.used = i - (n - (64 - r.used)) by omega]
      · simp [w, show ¬ i - (n - (64 - r.used)) < 64 - r.used by omega]
    · simp [q, show ¬ n - (64 - r.used) ≤ i by omega]
variable {L a b : Nat} {c : List Int} {l out : List Nat} {r r' : Dec.Bits}
/-- A next state is a state. -/
theorem next_lt (v : Valid L c) (ha : a < 2 ^ L) (bs : List Bool) : (cell L c a).base + value (cell L c a).bits bs < 2 ^ L := by
  have := (Dec.cell_ok v ha).2.2; have := value_lt (n := (cell L c a).bits) (bs := bs); omega
theorem bits_le (L : Nat) (c : List Int) (u : Nat) : (cell L c u).bits ≤ L := by rw [cell_num]; exact Nat.sub_le _ _
/-- The reader loads more. -/
theorem At.fill (h : At L c l out a b r) (ok : r'.Ok l) (u : r'.used ≤ 64) (e : r'.at = r.at) : At L c l out a b r' := ⟨ok, u, h.states, h.last, h.long, by rw [e]; exact h.turned⟩
/-- One symbol, whose state has its bits. -/
theorem At.step (h : At L c l out a b r) (v : Valid L c) (hb : (cell L c a).bits ≤ r.at) (ok : r'.Ok l) (u : r'.used ≤ 64) (e : r'.at = r.at - (cell L c a).bits) :
    At L c l (out ++ [(cell L c a).sym]) b ((cell L c a).base + value (cell L c a).bits (below (Huff.stream l) r.at)) r' :=
  ⟨ok, u, ⟨h.states.2, next_lt v h.states.1 _⟩, h.last, h.long, by rw [e]; exact h.turned.step hb⟩
/-- The end: a state that does not have its bits. -/
theorem At.end (h : At L c l out a b r) (hb : r.at < (cell L c a).bits) : Decoded L c l (out ++ [(cell L c a).sym, (cell L c b).sym]) :=
  ⟨h.last, h.long, h.turned.last hb (by simp)⟩
/-- Too many symbols. -/
theorem At.many (h : At L c l out a b r) (n : 255 ≤ out.length) {ws : List Nat} (hw : ws.length ≤ 255) : ¬ Decoded L c l ws := fun d => by
  have := h.turned.over (r := out.length) (by omega) (Nat.le_refl _)
  rw [show whole L c (backward l) out.length = some ws from turns_room d.2.2 (by omega)] at this
  cases this
theorem last_getD (l : List Nat) : l.getLast?.getD 0 = l.getLastD 0 := (List.getLastD_eq_getLast? ..).symm
/-- The start: the two first states. -/
theorem At.start (hl : ∀ b ∈ l, b < 256) (h0 : l.getLastD 0 ≠ 0) {r0 r1 r2 : Dec.Bits} (e0 : r0.at = Huff.start l) (h : 2 * L ≤ r0.at) (e1 : r1.at = r0.at - L) (e2 : r2.at = r1.at - L) (ok : r2.Ok l) (u : r2.used ≤ 64) :
    At L c l [] (value L (below (Huff.stream l) r0.at)) (value L (below (Huff.stream l) r1.at)) r2 := by
  have q := backward_eq hl h0
  refine ⟨ok, u, ⟨value_lt, value_lt⟩, by rwa [last_getD], by rw [q, below_length, ← e0]; exact h, fun r => ?_⟩
  show turns _ _ _ _ _ = _
  rw [q, below_drop, below_drop, e2, e1, e0]; simp [show Huff.start l - 2 * L = Huff.start l - L - L by omega]
theorem short_none (hl : ∀ b ∈ l, b < 256) {r0 : Dec.Bits} (e0 : l.getLastD 0 ≠ 0 → r0.at = Huff.start l) (h : r0.at < 2 * L) (ws : List Nat) : ¬ Decoded L c l ws := fun d => by
  have h0 : l.getLastD 0 ≠ 0 := by rw [← last_getD]; exact d.1
  have := d.2.1; rw [backward_eq hl h0, below_length, ← e0 h0] at this; omega
end Zstd.Input
