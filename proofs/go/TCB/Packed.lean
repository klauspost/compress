import TCB.Coded
/-! What huff0's `Compress1X` and `Compress4X` promise zstd's encoder: literals that a decoder reads back, with the table in front of them or with the one that it has already. -/
namespace Zstd.Written
open Zstd.Huff Zstd.Input
/-- A table of a `Scratch`: the length and the code of each symbol, up to the last that has one, and the `TableLog`. Without symbols there is no table. -/
structure Tab where
  lens : List Nat
  vals : List Nat
  L : Nat
/-- No table, or a complete code of at most 11 bits. -/
def Tab.Ok (t : Tab) : Prop := t.lens = [] ∨ Code t.lens t.vals t.L ∧ t.L ≤ 11
/-- `ReusePolicy`. -/
inductive Policy | allow | prefer | none | must
  deriving DecidableEq
/-- What a `Scratch` keeps from one call to the next: `Reuse`, `prevTable`, `oldTable`, `canRestore`, `count`, `clearCount` and `maxCount`. -/
structure Held where
  reuse : Policy
  prev : Tab
  old : Tab
  restore : Bool
  counts : List Nat
  clear : Bool
  most : Nat
/-- What a call needs, and leaves behind. A new `Scratch` is like this. The counts are 0, or `prepare` clears them, so they are those of the input alone. -/
structure Held.Ready (d : Held) : Prop where
  prev : d.prev.Ok
  old : d.restore = true → d.old.Ok
  most : d.most = 0
  clean : d.clear = true ∨ ∀ c ∈ d.counts, c = 0
/-- One stream, or four with the sizes of three, behind `dst`. -/
def Streams (four : Bool) (dst new src lens : List Nat) (L : Nat) : Prop := if four then Streamed4 dst new src lens L else Streamed dst new src lens L
/-- What a call returns: the output with its two parts `OutTable` and `OutData`, and `reUsed`; `ErrUseRLE`; `ErrIncompressible`; or another error. zstd writes the bytes as they are for
`ErrIncompressible` alone, and `EncodeAll` panics on the last kind. -/
inductive Result
  | packed (out table data : List Nat) (reused : Bool)
  | rle
  | incompressible
  | refused
/-- What an error leaves. A table that a decoder does not have never becomes `prevTable`: it stays, or there is none. With `ReusePolicyNone` there is none, because the table can be one of an
earlier frame. -/
def Left (d e : Held) : Prop := (e.prev.lens = [] ∨ d.reuse ≠ .none ∧ e.prev = d.prev) ∧ e.restore = false
/-- What a call with the input `src` and the `TableLog` `log` does. `d` is the `Scratch` before the call and `e` afterwards. -/
def Packed (four : Bool) (log : Nat) (src : List Nat) (d e : Held) : Result → Prop
  /- A new table and streams for its codes. It becomes `prevTable`, for blocks that reuse it, and `RestorePrevTable` can go back to the one before. -/
  | .packed out table data false => out = table ++ data ∧ out.length < src.length ∧
      e.prev.lens ≠ [] ∧ e.prev.Ok ∧ Appended [] table e.prev.lens e.prev.L ∧ Streams four table out src e.prev.lens e.prev.L ∧
      e.restore = true ∧ (if d.reuse = .none then e.old.lens = [] else e.old = d.prev)
  /- Streams alone, for the codes of `prevTable`, which stays. That is never so with `ReusePolicyNone`. -/
  | .packed out table data true => table = [] ∧ data = out ∧ out.length < src.length ∧ d.reuse ≠ .none ∧
      d.prev.lens ≠ [] ∧ Streams four [] out src d.prev.lens d.prev.L ∧ e.prev = d.prev ∧ e.restore = false
  /- All bytes are the same, so zstd may write the first and how many there are. -/
  | .rle => (∀ b ∈ src, src.head? = some b) ∧ Left d e
  | .incompressible => Left d e
  /- `prepare` does not take the call. -/
  | .refused => (2 ^ 18 ≤ src.length ∨ log ≠ 0 ∧ (log < 5 ∨ 11 < log)) ∧ e = { d with restore := false }
/-- The contract, for `src ≠ []`: Go returns `ErrUseRLE` for an empty input, too. `src` shares no memory with `Out`, and is unchanged. -/
def Packs (four : Bool) (log : Nat) (src : List Nat) (d e : Held) (r : Result) : Prop := e.Ready ∧ e.reuse = d.reuse ∧ Packed four log src d e r

/-! What follows for a decoder. This speaks of the output and the input alone, but for `lens` and `L`, which are what the next block may reuse. -/
/-- A new table: whatever a reader takes from the front of `out` are the weights `ws`, with one log for them, and the rest is `data`. With the table for them it gets `src` from
`data`, and there is such a table. The weights are written by the stricter rules of `Header`, so that readers that refuse more than Go does take them too. -/
def Back (four : Bool) (src out lens : List Nat) (L : Nat) : Prop := ∃ ws data, Taken out ws data ∧ Whole L ws ∧ ws.map (length L) = lens ∧
  (∀ ws' rest', Taken out ws' rest' → ws' = ws ∧ rest' = data) ∧ (∀ L', Whole L' ws → L' = L) ∧
  Streams four [] data src lens L ∧ (∃ T, Reads T lens L) ∧ ∃ hdr, out = hdr ++ data ∧ Header hdr ws.dropLast
/-- To prove from the contract. -/
def PackedBack : Prop := ∀ four log src d e out table data, Packed four log src d e (.packed out table data false) → Back four src out e.prev.lens e.prev.L
/-- To prove, for the start of the chain: a new `Scratch` is ready, and so is one after `RestorePrevTable` or `TransferCTable` from one that is. -/
def Held.new : Held := ⟨.allow, ⟨[], [], 0⟩, ⟨[], [], 0⟩, false, List.replicate 256 0, false, 0⟩
def Held.restored (d : Held) : Held := if d.restore then { d with prev := d.old, old := ⟨[], [], d.old.L⟩, restore := false } else d
def Held.transferred (d s : Held) : Held := { d with prev := s.prev, restore := false }
def Chain : Prop := Held.new.Ready ∧ (∀ d : Held, d.Ready → d.restored.Ready) ∧ ∀ d s : Held, d.Ready → s.Ready → (d.transferred s).Ready
/-! A Go `Scratch` in these terms. -/
def policy (n : Nat) : Policy := if n = 0 then .allow else if n = 1 then .prefer else if n = 2 then .none else .must
/-- The fields of a `Scratch`: `Reuse`, `TableLog`, `srcLen`, `count`, `symbolLen`, the three tables, `canRestore`, `clearCount`, `maxCount`, `Out` and `OutTable`. -/
structure Pk where
  reuse : Policy
  (log src : Nat)
  counts : List Nat
  syms : Nat
  (cur prev old : Tab)
  (restore clear : Bool)
  most : Nat
  (out table : List Nat)
/-- A Go `Scratch` like that. It is a macro, because the type is made later, in `packgo_gen`. -/
macro "pk% " d:ident : term => `((⟨Zstd.Written.policy ($d).Reuse.toNat, ($d).TableLog.toNat, ($d).srcLen.toInt.toNat, ($d).count.data.toList.map (·.toNat), ($d).symbolLen.toNat,
  ⟨($d).cTable.data.toList.map (·.nBits.toNat), ($d).cTable.data.toList.map (·.val.toNat), ($d).actualTableLog.toNat⟩, ⟨($d).prevTable.data.toList.map (·.nBits.toNat), ($d).prevTable.data.toList.map (·.val.toNat), ($d).prevTableLog.toNat⟩,
  ⟨($d).oldTable.data.toList.map (·.nBits.toNat), ($d).oldTable.data.toList.map (·.val.toNat), ($d).oldTableLog.toNat⟩, ($d).canRestore, ($d).clearCount,
  ($d).maxCount.toInt.natAbs, ($d).Out.data.toList.map (·.toNat), ($d).OutTable.data.toList.map (·.toNat)⟩ : Zstd.Written.Pk))
def Pk.held (d : Pk) : Held := ⟨d.reuse, d.prev, d.old, d.restore, d.counts, d.clear, d.most⟩
/-- What a call may be given. -/
def Pk.Ready (d : Pk) : Prop := d.held.Ready ∧ d.counts.length = 256

/-- `counts` are those of `src`. -/
def Tally (counts src : List Nat) : Prop := counts.length = 256 ∧ ∀ k, counts.getD k 0 = src.count k
/-- `syms` is the last symbol that is used, and 1. -/
def Last (counts : List Nat) (syms : Nat) : Prop := 1 ≤ syms ∧ syms ≤ 256 ∧ counts.getD (syms - 1) 0 ≠ 0 ∧ ∀ k, syms ≤ k → counts.getD k 0 = 0
/-- When a new table is made: `src` has two different bytes at least. -/
structure Pk.Two (d : Pk) (src : List Nat) : Prop where
  tally : Tally d.counts src
  last : Last d.counts d.syms
  two : ∃ i, i < d.syms - 1 ∧ d.counts.getD i 0 ≠ 0
  src : d.src = src.length ∧ src.length < 2 ^ 18
  log : 5 ≤ d.log ∧ d.log ≤ 11
end Zstd.Written
