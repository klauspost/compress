import Zstd.Dec.Next
import Zstd.Dec.Cell
/-! The reads for one sequence, as the format has them. -/
namespace Zstd.Dec
open Zstd.Seq

/-- The part of `one` that reads, and the other part. -/
def pre (T : Part → Nat → Cell) (N : Nat) (last : Bool) (s : Part → Cell) (p : Nat) : Option ((Part → Nat) × (Part → Cell) × Nat) := do
  let (v, p) ← nums N s p
  let (s, p) ← if last then some (s, p) else states T N s p
  some (v, s, p)
def fin (v : Part → Nat) (s : Part → Cell) (p : Nat) (r : Prev) (lits : Nat) : Option (Seq × State) :=
  if (offset (v .off) (v .ll) r).1 = 0 ∨ lits < v .ll then none
  else some (⟨v .ll, v .ml, (offset (v .off) (v .ll) r).1⟩, ⟨p, s, (offset (v .off) (v .ll) r).2, lits - v .ll⟩)
theorem one_eq (T : Part → Nat → Cell) (N : Nat) (last : Bool) (x : State) :
    one T N last x = (pre T N last x.s x.p).bind fun y => fin y.1 y.2.1 y.2.2 x.r x.lits := by
  simp only [one, pre, fin]
  cases nums N x.s x.p with
  | none => rfl
  | some y => cases last with
    | true => rfl
    | false => cases h : states T N x.s y.2 with
      | none => simp [h]
      | some z => simp [h]

/-- How many bits a sequence takes. -/
def need (s : Part → Cell) (last : Bool) : Nat :=
  (s .off).extra + (s .ml).extra + (s .ll).extra + if last then 0 else (s .ll).bits + (s .ml).bits + (s .off).bits
theorem take_some {N p n : Nat} (h : n ≤ p) : take N p n = some (N / 2 ^ (p - n) % 2 ^ n, p - n) := ite_eq_left h
theorem take_no {N p n : Nat} (h : ¬ n ≤ p) : take N p n = none := ite_eq_right h

theorem pre_none {T : Part → Nat → Cell} {N : Nat} {last : Bool} {s : Part → Cell} {p : Nat} (h : p < need s last) : pre T N last s p = none := by
  simp only [need] at h
  by_cases h1 : (s .off).extra ≤ p
  case neg => simp [pre, nums, take_no h1]
  by_cases h2 : (s .ml).extra ≤ p - (s .off).extra
  case neg => simp [pre, nums, take_some h1, take_no h2]
  by_cases h3 : (s .ll).extra ≤ p - (s .off).extra - (s .ml).extra
  case neg => simp [pre, nums, take_some h1, take_some h2, take_no h3]
  cases last with
  | true => simp only [ite_true] at h; omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    by_cases h4 : (s .ll).bits ≤ p - (s .off).extra - (s .ml).extra - (s .ll).extra
    case neg => simp [pre, nums, states, take_some h1, take_some h2, take_some h3, take_no h4]
    by_cases h5 : (s .ml).bits ≤ p - (s .off).extra - (s .ml).extra - (s .ll).extra - (s .ll).bits
    case neg => simp [pre, nums, states, take_some h1, take_some h2, take_some h3, take_some h4, take_no h5]
    have h6 : ¬ (s .off).bits ≤ p - (s .off).extra - (s .ml).extra - (s .ll).extra - (s .ll).bits - (s .ml).bits := by omega
    simp [pre, nums, states, take_some h1, take_some h2, take_some h3, take_some h4, take_some h5, take_no h6]

/-- **The reads of a sequence are the format's**, if the stream does not end in them. After the first two, the reader may have been refilled: it is then at byte
`c2`, with `r2` bits used. In the end, `r3` are. -/
theorem pre_ok {T : Part → Nat → Cell} {N c r c2 r2 r3 : Nat} {last : Bool} {s : Part → Cell} {g gs : Part → Nat} (hr : r ≤ 64)
    (g1 : Got N c r (s .off).extra (g .off)) (g2 : Got N c (r + (s .off).extra) (s .ml).extra (g .ml)) (e : 8 * c2 + (r + (s .off).extra + (s .ml).extra) = 8 * c + r2)
    (g3 : Got N c2 r2 (s .ll).extra (g .ll)) (g4 : last = false → Got3 N c2 (r2 + (s .ll).extra) (fun p => (s p).bits) gs)
    (e3 : r3 = r2 + (s .ll).extra + if last then 0 else (s .ll).bits + (s .ml).bits + (s .off).bits) (h1 : r + (s .off).extra + (s .ml).extra ≤ 64 ∨ c = 0) :
    (r3 ≤ 64 → pre T N last s (8 * c + 64 - r) = some (fun p => (s p).base + g p, fun p => if last then s p else T p ((s p).next + gs p), 8 * c2 + 64 - r3)) ∧
    (64 < r3 → c2 = 0 → pre T N last s (8 * c + 64 - r) = none) := by
  refine ⟨fun h => ?_, fun h hc => pre_none (by simp only [need]; omega)⟩
  have h2 : r + (s .off).extra + (s .ml).extra ≤ 64 := by omega
  have t1 := g1.take (by omega); have t2 := g2.take (by omega); have t3 := g3.take (by omega)
  have z : 8 * c + 64 - (r + (s .off).extra + (s .ml).extra) = 8 * c2 + 64 - r2 := by omega
  rw [z] at t2
  cases last with
  | true =>
    simp only [ite_true, Nat.add_zero] at e3
    subst e3
    simp only [pre, nums, t1, t2, t3, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq, Prod.mk.injEq, and_true]
    exact funext fun p => by cases p <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false] at e3
    obtain ⟨a1, a2, a3⟩ := (g4 rfl).eq (by omega)
    have t4 := a1.take (by omega); have t5 := a2.take (by omega); have t6 := a3.take (by omega)
    rw [show r2 + (s .ll).extra + (s .ll).bits + (s .ml).bits + (s .off).bits = r3 by omega] at t6
    simp only [pre, nums, states, t1, t2, t3, t4, t5, t6, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq, and_true]
    exact ⟨funext fun p => by cases p <;> rfl, funext fun p => by cases p <;> rfl⟩
end Zstd.Dec
