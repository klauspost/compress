import Zstd.Call
import Zstd.Xxh.Blocks
import Zstd.Xxh.Contract
/-! `SumPre` and `BlocksPre` of `Xxh/Contract.lean` as the regions of the proof's machine, runs there, and what they leave as `SumPost` and `BlocksPost`. -/
namespace Zstd.Xxh
open Zstd.Asm
open VG (Mem Addr Region InRegions)

variable {g : Given} {d P : Addr} {mem mem' : Mem} {a : Arch} {u : St} {sl : Nat → Nat}
/-- The words at `P` are the arguments. -/
theorem words (mem : Mem) (P : Addr) (i : Nat) : (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = num mem P (8 * i) := by
  rw [num, at64, ← at_read, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem word0 {b : Addr} (h : mem.readW P 64 = b) : num mem P (8 * 0) = b.toNat := by
  rw [num, ← h]; congr 2; exact BitVec.add_zero P

/-! ### `Sum64` -/
@[reducible] def sumReg (g : Given) : K → Region | .k1 => ⟨g.b, g.n⟩ | .k9 => ⟨g.primes, 40⟩ | _ => ⟨0, 0⟩
@[reducible] def sumWorld (g : Given) (P : Addr) (mem : Mem) : World := .of (sumReg g) [] fun i => num mem P (8 * i)
/-- Three words of arguments and a result, for a function that has no frame and names the variable `primes`. -/
def sumLay : Lay := ⟨3, 8, 8, 0, 0, some "primes"⟩

theorem SumPre.fixed (h : SumPre g P mem) (sp : 8 ≤ P.toNat) : Fixed (sumWorld g P mem) sumLay P.toNat (g.sumRd P) (sumWr P) :=
  fixed_of (rk := [.k1, .k9]) h.places rfl rfl (fun k => by cases k <;> simp) (by simp) (by decide) sp
theorem SumPre.run (h : SumPre g P mem) (sp : 8 ≤ P.toNat) (a : Arch) (s : St) :
    Run (Sum.code a) (sumWorld g P mem) (fun _ => True) (Sum.code a .entry) s :=
  sum a ⟨rfl, (h.fixed sp).hi .k1, rfl⟩ (fun _ => trivial) (word0 h.args.1) h.args.2 s
theorem SumPre.post (h : SumPre g P mem) (sp : 8 ≤ P.toNat) (r : MRel (sumWorld g P mem) sumLay P.toNat mem mem' u.mem u.rt sl) : SumPost P mem mem' := by
  intro x hx
  have top : P.toNat + 8 * 3 + 8 < 281474976710656 := (h.fixed sp).top
  have e : (P + 24).toNat = P.toNat + 24 := by bv_omega
  have := out_of hx (List.mem_singleton.mpr rfl) (by rw [e]; omega)
  exact r.same x (fun k w => by cases k <;> exact absurd w Bool.false_ne_true) (by rw [e] at this; exact this) (by simp only [sumLay]; omega)

/-! ### `writeBlocks` -/
@[reducible] def blocksReg (g : Given) (d : Addr) : K → Region | .k0 => ⟨d, 32⟩ | .k1 => ⟨g.b, g.n⟩ | .k9 => ⟨g.primes, 40⟩ | _ => ⟨0, 0⟩
@[reducible] def blocksWorld (g : Given) (d P : Addr) (mem : Mem) : World := .of (blocksReg g d) [.k0] fun i => num mem P (8 * i)
/-- Four words of arguments and a result, above a frame of 128 bytes, which it does not use, and what Go saves. -/
def blocksLay : Arch → Lay | .amd64 => ⟨4, 8, 144, 0, 0, some "primes"⟩ | .arm64 => ⟨4, 8, 152, 0, 0, some "primes"⟩

theorem BlocksPre.fixed (h : BlocksPre g d P mem) (sp : (blocksLay a).sp ≤ P.toNat) :
    Fixed (blocksWorld g d P mem) (blocksLay a) P.toNat (g.blocksRd P) (blocksWr d P) :=
  fixed_of (rk := [.k1, .k9]) h.places (by cases a <;> rfl) (by cases a <;> rfl) (fun k => by cases k <;> simp) (by decide) (by cases a <;> decide) sp
theorem BlocksPre.run (h : BlocksPre g d P mem) (sp : (blocksLay a).sp ≤ P.toNat) (s : St) :
    Run (Blocks.code a) (blocksWorld g d P mem) (fun t => t.rt = g.n / 32 * 32) (Blocks.code a .entry) s := by
  have X := h.fixed sp
  exact blocks a ⟨rfl, X.hi .k1, rfl⟩ rfl (X.hi .k0) rfl h.some (word0 h.args.1) h.args.2.1 h.args.2.2 s
theorem BlocksPre.post (h : BlocksPre g d P mem) (sp : (blocksLay a).sp ≤ P.toNat) (o : u.rt = g.n / 32 * 32)
    (r : MRel (blocksWorld g d P mem) (blocksLay a) P.toNat mem mem' u.mem u.rt sl) : BlocksPost g d P mem mem' := by
  have X := h.fixed sp
  have top : P.toNat + 8 * 4 + 8 < 281474976710656 := by cases a <;> exact X.top
  have e : (P + 32).toNat = P.toNat + 32 := by bv_omega
  refine ⟨?_, fun x hx => ?_⟩
  · have := r.rt; rw [o] at this; rw [← this, num_eq, ← at_read]
    cases a <;> simp only [blocksLay, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have n1 := out_of hx (b := d) (n := 32) (by simp [blocksWr]) (X.hi .k0)
    have n2 := out_of hx (b := P + 32) (n := 8) (by simp [blocksWr]) (by rw [e]; omega)
    rw [e] at n2
    exact r.same x (fun k w => by cases k <;> first | exact n1 | exact absurd w Bool.false_ne_true) (by cases a <;> exact n2) (by cases a <;> simp only [blocksLay] <;> omega)
end Zstd.Xxh
