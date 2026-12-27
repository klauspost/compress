import Zstd.TCB.Seq
set_option autoImplicit false
/-! How Go has the cells of its decoding tables in memory, and which are good. `decode` and `decodeSync` share it. -/
namespace Zstd.Dec
open Zstd.Seq

/-- A cell is a number of 64 bits, `decSymbol` in Go. For offsets, Go's numbers are less than the format's Offset_Value: by 3 if there is more than
one extra bit, and else by 1. So those from 3 on are the offsets themselves. -/
def cell (p : Part) (w : Nat) : Cell where
  bits := w % 256
  extra := w / 256 % 256
  next := w / 65536 % 65536
  base := w / 4294967296 + match p with | .off => if w / 256 % 256 ≤ 1 then 1 else 3 | _ => 0
/-- What the decoders need of the cells of a table of `n` cells. For offsets, see "Offset Codes", 3.1.1.3.2.1.1: the number is `2 ^ extra` and more, and Go takes
no code above 30. For the lengths, this is **less than the format says**: every row of Tables 16 and 17 is allowed, but so are bases and extra bits that no row has. The
theorems then hold for more tables than Go makes. `go/zstdgo` proves that Go makes the right ones. -/
structure Valid (n : Nat) (p : Part) (c : Cell) : Prop where
  next : c.next + 2 ^ c.bits ≤ n
  num : match p with
    | .ll => c.extra ≤ 16 ∧ c.base + 2 ^ c.extra ≤ 131072
    | .ml => c.extra ≤ 16 ∧ 3 ≤ c.base ∧ c.base + 2 ^ c.extra ≤ 131075
    | .off => c.extra ≤ 30 ∧ c.base = 2 ^ c.extra
end Zstd.Dec
