import Zstd.Fse.Contract
import Zstd.Spec.Test
/-! `Pre` can hold: a memory with the RFC's distribution of literal lengths. Without one, the theorems could be about nothing. -/
namespace Zstd.Fse
open VG
def sample : Given := ⟨0x10000, 0x2000, 0x20000, 0x21000, 0x22000, 0x23000, 6, literalLengths⟩
def sampleMem : Mem := fun a =>
  let n := a.toNat
  let num (v w : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ (n % w))
  if n / 8 = 0x1000 / 8 then num 0x10000 8 else if n / 8 = 0x1008 / 8 then num 0x2000 8
  else if n / 8 = 0x2000 / 8 then num 0x20000 8 else if n / 8 = 0x2008 / 8 then num 0x21000 8
  else if n / 8 = 0x2010 / 8 then num 0x22000 8 else if n / 8 = 0x2018 / 8 then num 0x23000 8
  else if n / 2 = 0x11000 / 2 then num literalLengths.length 2 else if n = 0x11002 then 6
  else if 0x21000 ≤ n ∧ n < 0x21000 + 2 * literalLengths.length then num (literalLengths.getD ((n - 0x21000) / 2) 0 % 65536).toNat 2
  else 0
/-- `Places`, as something to compute. -/
theorem places_of {rd wr : List Region} (h : (∀ r ∈ rd ++ wr, r.base.toNat + r.len < 2 ^ 48) ∧
    let sep : Region → Region → Prop := fun a b => a.base.toNat + a.len ≤ b.base.toNat ∨ b.base.toNat + b.len ≤ a.base.toNat
    wr.Pairwise sep ∧ ∀ w ∈ wr, ∀ r ∈ rd, sep w r) : Places rd wr := by
  obtain ⟨lo, p1, p2⟩ := h
  have go : ∀ {a b : Region}, a ∈ rd ++ wr → b ∈ rd ++ wr → (a.base.toNat + a.len ≤ b.base.toNat ∨ b.base.toNat + b.len ≤ a.base.toNat) → a.Disjoint b := by
    intro a b ha hb h x h1 h2; have := lo a ha; have := lo b hb
    simp only [Region.Contains] at h1 h2; bv_omega
  exact ⟨lo, p1.imp_of_mem fun h1 h2 h => go (List.mem_append_right _ h1) (List.mem_append_right _ h2) h,
    fun w hw r hr => go (List.mem_append_right _ hw) (List.mem_append_left _ hr) (p2 w hw r hr)⟩
example : Pre sample 0x1000 sampleMem where
  valid := ⟨by decide, by decide, by decide⟩
  few := by decide
  args := by decide +kernel
  ptrs := by decide +kernel
  symbolLen := by decide +kernel
  log := by decide +kernel
  norm := by decide +kernel
  low := by decide
  places := places_of (by decide +kernel)
end Zstd.Fse
