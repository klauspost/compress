import Zstd.Spec.Enc
import Zstd.Spec.Seq
/-! **Decoding what the encoder writes gives the sequences back.** `Spec/Enc.lean` says what `encodeSeqs` writes, and `Spec/Seq.lean` how the format reads it. Both are
trusted, and this proves that they fit together, if each decoding table undoes its encoding table. That Go builds such a pair is not proved,
nor that it gives each length the right code: what is read back is the base of the code that the encoder was given, and the extra bits. `Spec/EncTest.lean`
checks it for the format's three predefined distributions. -/
namespace Zstd.Enc
open Zstd.Seq (Cell take nums states)

def Part.dec : Part → Seq.Part | .off => .off | .ml => .ml | .ll => .ll
def _root_.Zstd.Seq.Part.enc : Seq.Part → Part | .off => .off | .ml => .ml | .ll => .ll
/-- The table `D` undoes `T` for the code `c`. Encoding `c` in one of the states `ok`, which count from `size` up, leads to another whose cell is one for `c`: it has its base
and its extra bits, and leads back to where the encoder was by the bits that left it. -/
def Undoes (T : Table) (D : Nat → Cell) (base : Nat → Nat) (size : Nat) (ok : Nat → Prop) (c : Nat) : Prop := ∀ s, ok s →
  let d := D (T.step s c - size)
  ok (T.step s c) ∧ d.bits = T.out s c ∧ d.next + s % 2 ^ T.out s c = s - size ∧ d.extra = T.extra c ∧ d.base = base c
/-- Reads `n` sequences from bit `p` of `N` down, and the states after each, by the format's rules. The result is their numbers, and the cells and the bit behind them. -/
def read (D : Seq.Part → Nat → Cell) (N : Nat) : Nat → (Seq.Part → Cell) × Nat → Option (List (Seq.Part → Nat) × (Seq.Part → Cell) × Nat)
  | 0, x => some ([], x)
  | n + 1, x => do
    let (l, y) ← read D N n x
    let (v, p) ← nums N y.1 y.2
    let y ← states D N y.1 p
    some (l ++ [v], y)

/-- `N` begins with the bits `b`. -/
def Has (N : Nat) (b : Bits) : Prop := N % 2 ^ b.len = b.val
theorem Has.take {N : Nat} {b : Bits} {v n : Nat} (h : Has N (b.add v n)) (l : b.val < 2 ^ b.len) : take N (b.add v n).len n = some (v % 2 ^ n, b.len) ∧ Has N b := by
  have e : N % (2 ^ b.len * 2 ^ n) = b.val + v % 2 ^ n * 2 ^ b.len := by rw [← Nat.pow_add]; exact h
  have p := Nat.two_pow_pos b.len
  have q : N / 2 ^ b.len % 2 ^ n = v % 2 ^ n := by rw [← Nat.mod_mul_right_div_self, e, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt l, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · simp only [Seq.take, Bits.add, Nat.le_add_left, ite_true, Nat.add_sub_cancel, q]
  · unfold Has; rw [← Nat.mod_mul_right_mod N (2 ^ b.len) (2 ^ n), e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l]
theorem add_lt {b : Bits} (l : b.val < 2 ^ b.len) (v n : Nat) : (b.add v n).val < 2 ^ (b.add v n).len := by
  simp only [Bits.add, Nat.pow_add]
  have a : v % 2 ^ n + 1 ≤ 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have := Nat.mul_le_mul_left (2 ^ b.len) a
  rw [Nat.mul_add, Nat.mul_comm _ (v % 2 ^ n)] at this; omega

variable {T : Part → Table} {D : Seq.Part → Nat → Cell} {base : Part → Nat → Nat} {size : Part → Nat} {ok : Part → Nat → Prop} {N : Nat}
/-- The cells of the decoder where the encoder is in the states `s`. -/
def cells (D : Seq.Part → Nat → Cell) (size : Part → Nat) (s : Part → Nat) (p : Seq.Part) : Cell := D p (s p.enc - size p.enc)
/-- The numbers that the format has for the sequence `q`: of each, the base of its code and its extra bits. -/
def value (T : Part → Table) (base : Part → Nat → Nat) (q : Seq) (p : Seq.Part) : Nat := base p.enc (q.code p.enc) + q.val p.enc % 2 ^ (T p.enc).extra (q.code p.enc)

theorem step_lt {x : Bits × (Part → Nat)} (l : x.1.val < 2 ^ x.1.len) (q : Seq) : (seqStep T x q).1.val < 2 ^ (seqStep T x q).1.len :=
  add_lt (add_lt (add_lt (add_lt (add_lt (add_lt l _ _) _ _) _ _) _ _) _ _) _ _
/-- One sequence, read back. -/
theorem read_step {x : Bits × (Part → Nat)} {q : Seq} (u : ∀ p, Undoes (T p) (D p.dec) (base p) (size p) (ok p) (q.code p)) (o : ∀ p, ok p (x.2 p)) (l : x.1.val < 2 ^ x.1.len)
    (h : Has N (seqStep T x q).1) : ∃ m, nums N (cells D size (seqStep T x q).2) (seqStep T x q).1.len = some (value T base q, m) ∧
      states D N (cells D size (seqStep T x q).2) m = some (cells D size x.2, x.1.len) ∧ Has N x.1 := by
  have l1 := add_lt l (x.2 .off) ((T .off).out (x.2 .off) (q.code .off))
  have l2 := add_lt l1 (x.2 .ml) ((T .ml).out (x.2 .ml) (q.code .ml))
  have l3 := add_lt l2 (x.2 .ll) ((T .ll).out (x.2 .ll) (q.code .ll))
  have l4 := add_lt l3 (q.val .ll) ((T .ll).extra (q.code .ll))
  have l5 := add_lt l4 (q.val .ml) ((T .ml).extra (q.code .ml))
  obtain ⟨t6, h⟩ := h.take l5
  obtain ⟨t5, h⟩ := h.take l4
  obtain ⟨t4, h⟩ := h.take l3
  obtain ⟨t3, h⟩ := h.take l2
  obtain ⟨t2, h⟩ := h.take l1
  obtain ⟨t1, h⟩ := h.take l
  simp only [List.foldl] at t1 t2 t3 t4 t5 t6
  obtain ⟨-, b1, n1, e1, a1⟩ := u .off _ (o .off)
  obtain ⟨-, b2, n2, e2, a2⟩ := u .ml _ (o .ml)
  obtain ⟨-, b3, n3, e3, a3⟩ := u .ll _ (o .ll)
  refine ⟨(((x.1.add (x.2 .off) ((T .off).out (x.2 .off) (q.code .off))).add (x.2 .ml) ((T .ml).out (x.2 .ml) (q.code .ml))).add (x.2 .ll)
    ((T .ll).out (x.2 .ll) (q.code .ll))).len, ?_, ?_, h⟩
  · simp only [nums, cells, seqStep, List.foldl, Seq.Part.enc, Part.dec] at e1 e2 e3 a1 a2 a3 ⊢
    rw [e1, t6]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [e2, t5]; simp only [Option.bind_some]
    rw [e3, t4]; simp only [Option.bind_some, a1, a2, a3]
    congr 2; funext p; cases p <;> rfl
  · simp only [states, cells, seqStep, Seq.Part.enc, Part.dec] at b1 b2 b3 n1 n2 n3 ⊢
    rw [b3, t3]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [b2, t2]; simp only [Option.bind_some]
    rw [b1, t1]; simp only [Option.bind_some, n1, n2, n3]
    congr 2; funext p; cases p <;> rfl
/-- **All of them.** A decoder that starts at the last bit written, in the states that the encoder ends with, reads the sequences from the first to the last, and comes to
where the encoder started. -/
theorem read_seqs (q : Nat → Seq) : ∀ (n : Nat) (x : Bits × (Part → Nat)), (∀ p j, j < n → Undoes (T p) (D p.dec) (base p) (size p) (ok p) ((q j).code p)) →
    (∀ p, ok p (x.2 p)) → x.1.val < 2 ^ x.1.len → Has N (seqs T q n x).1 →
    read D N n (cells D size (seqs T q n x).2, (seqs T q n x).1.len) = some ((List.range n).map fun j => value T base (q j), cells D size x.2, x.1.len) ∧ Has N x.1
  | 0, _, _, _, _, h => ⟨rfl, h⟩
  | n + 1, x, u, o, l, h => by
    obtain ⟨r, h⟩ := read_seqs q n (seqStep T x (q n)) (fun p j hj => u p j (by omega)) (fun p => (u p n (by omega) _ (o p)).1) (step_lt l _) h
    obtain ⟨m, a, b, h⟩ := read_step (fun p => u p n (by omega)) o l h
    refine ⟨?_, h⟩
    simp only [read, seqs, r, Option.bind_eq_bind, Option.bind_some, a, b, List.range_succ, List.map_append, List.map_cons, List.map_nil]
end Zstd.Enc
