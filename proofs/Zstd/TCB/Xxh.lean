import Zstd.TCB.Call
set_option autoImplicit false
/-! What xxhash's two functions, `Sum64(b []byte) uint64` and `writeBlocks(s *Digest, b []byte) int`, are given and what they promise, the same for both architectures.
The theorems, `sum64_vg` and `writeBlocks_vg` in `AMD64/Xxh.lean` and `ARM64/Xxh.lean`, say that `Pre` leads to `Post`.

**This says nothing about the value of the hash.** It is any number here. What is promised is that the functions return, that they read only the bytes that they
are given and Go's five constants, and that they write only their results. -/
namespace Zstd.Xxh
open VG

/-- The `n` bytes at `b`; and Go's variable `primes`, of which the functions read 5 numbers, whatever they are. -/
structure Given where
  (b primes : Addr)
  n : Nat
variable (g : Given)

/-! ### `Sum64`, with its arguments at `P` -/
def Given.sumRd (P : Addr) : List Region := [⟨P, 24⟩, ⟨g.b, g.n⟩, ⟨g.primes, 40⟩]
def sumWr (P : Addr) : List Region := [⟨P + 24, 8⟩]
/-- The slice may be empty, and its pointer 0. -/
structure SumPre (P : Addr) (mem : Mem) : Prop where
  args : mem.readW P 64 = g.b ∧ num mem P 8 = g.n
  places : Places (g.sumRd P) (sumWr P)
/-- Only the result changes. -/
def SumPost (P : Addr) (mem mem' : Mem) : Prop := ∀ a, ¬ InRegions (sumWr P) a 1 → mem' a = mem a

/-! ### `writeBlocks`, with its arguments at `P` and the `Digest` at `s` -/
def Given.blocksRd (P : Addr) : List Region := [⟨P, 32⟩, ⟨g.b, g.n⟩, ⟨g.primes, 40⟩]
/-- The first 32 bytes of the digest are its state. The bytes that are hashed may be in the digest too, behind these, as Go has it. -/
def blocksWr (s P : Addr) : List Region := [⟨s, 32⟩, ⟨P + 32, 8⟩]
/-- There are at least 32 bytes, which Go's callers check. -/
structure BlocksPre (s P : Addr) (mem : Mem) : Prop where
  args : mem.readW P 64 = s ∧ num mem P 8 = g.b.toNat ∧ num mem P 16 = g.n
  some : 32 ≤ g.n
  places : Places (g.blocksRd P) (blocksWr s P)
structure BlocksPost (s P : Addr) (mem mem' : Mem) : Prop where
  /-- The result is how many bytes there are in whole blocks of 32. -/
  result : num mem' P 32 = g.n / 32 * 32
  /-- Only the state and the result change. -/
  same : ∀ a, ¬ InRegions (blocksWr s P) a 1 → mem' a = mem a
end Zstd.Xxh
