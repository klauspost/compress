set_option autoImplicit false
/-! How zstd's encoder writes sequences, the other way around from RFC 8878, 3.1.1.3.2.1: with FSE tables that take a state and a code to the bits that
leave the state and to the next state, into a stream that grows at its high end. -/
namespace Zstd.Enc

/-- The three numbers of a sequence. Each has a code, with its own FSE table and state, and extra bits. -/
inductive Part | off | ml | ll
  deriving DecidableEq
def Part.n : Part → Nat | .off => 0 | .ml => 1 | .ll => 2
structure Seq where
  (val code : Part → Nat)

/-- The bits written so far, as a number, and how many they are. -/
structure Bits where
  (val len : Nat)
/-- Writes the low `n` bits of `v` above them. -/
def Bits.add (b : Bits) (v n : Nat) : Bits := ⟨b.val + v % 2 ^ n * 2 ^ b.len, b.len + n⟩

/-- An encoding table: by code, `deltaNbBits`, `deltaFindState` and the number of extra bits, and by place the next state. -/
structure Table where
  bits : Nat → Nat
  find : Nat → Int
  extra : Nat → Nat
  next : Nat → Nat
variable (T : Table) (s c : Nat)
/-- How many bits leave the state `s` for the code `c`, the place in the table, and the next state. -/
def Table.out : Nat := (s + T.bits c) % 2 ^ 32 / 2 ^ 16
def Table.place : Int := ((s / 2 ^ T.out s c : Nat) : Int) + T.find c
def Table.step : Nat := T.next (T.place s c).toNat

/-- One sequence: the bits that leave the three states, and then the extra bits of the three numbers. -/
def seqStep (T : Part → Table) (x : Bits × (Part → Nat)) (q : Seq) : Bits × (Part → Nat) :=
  let state (b : Bits) (p : Part) := b.add (x.2 p) ((T p).out (x.2 p) (q.code p))
  let extra (b : Bits) (p : Part) := b.add (q.val p) ((T p).extra (q.code p))
  ([.ll, .ml, .off].foldl extra ([.off, .ml, .ll].foldl state x.1), fun p => (T p).step (x.2 p) (q.code p))
/-- The sequences 0 to `n - 1` of `q`, the last one first, from what is written and the states in `x`. -/
def seqs (T : Part → Table) (q : Nat → Seq) : Nat → Bits × (Part → Nat) → Bits × (Part → Nat)
  | 0, x => x
  | n + 1, x => seqs T q n (seqStep T x (q n))
end Zstd.Enc
