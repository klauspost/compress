import Bridge.StartSpec
import Bridge.DecFacts
/-! Facts about `Bridge/StartSpec.lean`: the 64 bits that `value` has, and the first states. -/
namespace Zstd.Dec
open Zstd.Seq
/-- Shift in `k` more bits from below. -/
theorem load_or {A k : Nat} (h : k ≤ 64) : A / 2 ^ k % 2 ^ 64 * 2 ^ k % 2 ^ 64 ||| A % 2 ^ k = A % 2 ^ 64 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h1 : i < k
  · simp [h1, show i < 64 by omega, show ¬ k ≤ i by omega]
  · by_cases h2 : i < 64
    · simp [h1, h2, show k ≤ i by omega, show i - k < 64 by omega, show i - k + k = i by omega]
    · simp [h1, h2]
theorem load {N c c' k : Nat} (h : k ≤ 8) (e : c = c' + k) : N / 2 ^ (8 * c) % 2 ^ 64 * 2 ^ (8 * k) % 2 ^ 64 ||| N / 2 ^ (8 * c') % 2 ^ (8 * k) = N / 2 ^ (8 * c') % 2 ^ 64 := by
  subst e
  rw [Nat.mul_add, Nat.pow_add, ← Nat.div_div_eq_div_mul]; exact load_or (by omega)
/-- Go's two shifts. -/
theorem shifts {v u n : Nat} (h1 : 1 ≤ n) (h : u + n ≤ 64) : v * 2 ^ u % 2 ^ 64 / 2 ^ (64 - n) = v / 2 ^ (64 - u - n) % 2 ^ n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h2 : i < n
  · simp [h2, show i + (64 - n) < 64 by omega, show u ≤ i + (64 - n) by omega, show i + (64 - n) - u = i + (64 - u - n) by omega]
  · simp [h2, show ¬ i + (64 - n) < 64 by omega]
theorem shifts_lt {x n : Nat} (hx : x < 2 ^ 64) (h : n ≤ 64) : x / 2 ^ (64 - n) < 2 ^ n := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; rwa [show n + (64 - n) = 64 by omega]
/-- The next bits of `value` are those of the stream. -/
theorem Bits.Ok.take {r : Bits} {inn : List Nat} (h : r.Ok inn) {n : Nat} (hn : r.used + n ≤ 64) :
    take (Huff.stream inn) r.at n = some (r.value / 2 ^ (64 - r.used - n) % 2 ^ n, 8 * r.cursor + 64 - (r.used + n)) := by
  unfold Seq.take Bits.at
  rw [if_pos (by omega), h.value]
  refine congrArg some (Prod.ext ?_ (by dsimp only; omega))
  dsimp only
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h2 : i < n
  · simp [h2, show i + (64 - r.used - n) < 64 by omega, show i + (64 - r.used - n) + 8 * r.cursor = i + (8 * r.cursor + 64 - r.used - n) by omega]
  · simp [h2]

/-- One of the three first states: the reader is at `r`, then at `r'`, and takes the word `i` of the table. -/
structure Took (N : Nat) (r r' : Bits) (log i : Nat) : Prop where
  over : 64 < r.used → 64 < r'.used
  index : i < 2 ^ log
  take : r.used ≤ 64 → take N r.at log = if r'.used ≤ 64 then some (i, r'.at) else none
theorem begun_of {g : In} {r0 r1 r2 r3 : Bits} {l o m : Nat} (h0 : r0.used ≤ 64) (h1 : Took (Huff.stream g.inn) r0 r1 (g.log .ll) l) (h2 : Took (Huff.stream g.inn) r1 r2 (g.log .off) o)
    (h3 : Took (Huff.stream g.inn) r2 r3 (g.log .ml) m) (e : g.cursor = r3.cursor ∧ g.used = r3.used)
    (sl : g.state .ll = (g.tab .ll).getD l 0) (so : g.state .off = (g.tab .off).getD o 0) (sm : g.state .ml = (g.tab .ml).getD m 0) : g.Begun r0.at := by
  have e3 : 8 * g.cursor + 64 - g.used = r3.at := by rw [e.1, e.2]; rfl
  unfold In.Begun
  rw [e3, e.2]
  unfold begin'
  rw [h1.take h0]
  by_cases c1 : r1.used ≤ 64
  · rw [if_pos c1]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [h2.take c1]
    by_cases c2 : r2.used ≤ 64
    · rw [if_pos c2]; simp only [Option.bind_some]
      rw [h3.take c2]
      by_cases c3 : r3.used ≤ 64
      · rw [if_pos c3]; simp only [Option.bind_some]
        refine ⟨c3, fun k => ?_, trivial⟩
        cases k
        · rw [sl]; rfl
        · rw [sm]; rfl
        · rw [so]; rfl
      · rw [if_neg c3]; simp only [Option.bind_none]; omega
    · rw [if_neg c2]; simp only [Option.bind_none]; exact h3.over (by omega)
  · rw [if_neg c1]; simp only [Option.bind_none]; exact h3.over (h2.over (by omega))
theorem good_of {g : In} {max : Nat} (hv : g.value = Huff.stream g.inn / 2 ^ (8 * g.cursor) % 2 ^ 64) (hc : g.cursor = 0 ∨ g.cursor + 8 ≤ g.inn.length) (hu : g.used ≤ 64 ∨ g.cursor = 0) (hu' : g.used < 200)
    (ht : ∀ p, Usable p (g.tab p) (g.log p) (g.most p)) (hs : ∀ p, ∃ i, i < 2 ^ g.log p ∧ g.state p = (g.tab p).getD i 0) (hm : max = g.most .ll + g.most .off + g.most .ml)
    (hp : (1 ≤ g.prev.r1 ∧ g.prev.r1 < 2 ^ 63) ∧ (1 ≤ g.prev.r2 ∧ g.prev.r2 < 2 ^ 63) ∧ 1 ≤ g.prev.r3 ∧ g.prev.r3 < 2 ^ 63) : g.Good max where
  reader := ⟨hv, hc, hu, hu'⟩
  size p := (ht p).size
  cells p c h := by
    rcases h with rfl | ⟨i, hi, rfl⟩
    · obtain ⟨i, hi, e⟩ := hs p; rw [e]; exact (ht p).cells i hi
    · exact (ht p).cells i hi
  max := ⟨hm, by have := (ht .ll).most; have := (ht .off).most; have := (ht .ml).most; simp at *; omega⟩
  prev := hp

/-- From the bytes of the stream to what `decode` decodes: `bitReader.init` finds the start, and `initialize` the states. -/
theorem In.Begun.sequences {g : In} (h : g.Begun (Huff.start g.inn)) (h0 : g.inn.getLastD 0 ≠ 0) (n lits : Nat) :
    g.decoded n lits = Dec.sequences g.table g.log g.prev g.inn n lits := by
  unfold In.Begun at h
  unfold In.decoded Dec.sequences
  rw [if_neg h0]
  cases e : begin' g.table (Huff.stream g.inn) g.log (Huff.start g.inn) with
  | none => rw [e] at h; rw [if_pos h]; rfl
  | some a =>
    obtain ⟨c, q⟩ := a
    rw [e] at h; dsimp only at h
    rw [if_neg (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, In.start]
    rw [h.2.2, funext h.2.1]
end Zstd.Dec
