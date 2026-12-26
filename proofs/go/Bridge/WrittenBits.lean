import Bridge.WrittenStream
/-! A bit writer: `nb` bits wait in `c`, and full bytes go to the output. -/
namespace Zstd.Written
open Zstd.Input
open Zstd.Huff (stream stream_lt)
/-- The bytes that are written, and the bits that wait. -/
structure Bits where
  (c nb : Nat) (out : List Nat)
/-- All bits so far, as a number, and how many. -/
def Bits.all (w : Bits) : Nat := stream w.out + w.c * 2 ^ (8 * w.out.length)
def Bits.at (w : Bits) : Nat := 8 * w.out.length + w.nb
def Bits.Ok (w : Bits) : Prop := w.c < 2 ^ w.nb ∧ ∀ x ∈ w.out, x < 256
/-- `n` bits of `v` more. -/
def Bits.Added (w w' : Bits) (v n : Nat) : Prop := w'.out = w.out ∧ w'.nb = w.nb + n ∧ w'.c = put w.c w.nb v n
/-- Some of the bits that waited are written. -/
def Bits.Moved (w w' : Bits) : Prop := ∃ l, w'.out = w.out ++ l ∧ (∀ x ∈ l, x < 256) ∧ w.nb = w'.nb + 8 * l.length ∧ w.c = stream l + w'.c * 2 ^ (8 * l.length)
theorem stream_append : ∀ a b : List Nat, stream (a ++ b) = stream a + stream b * 2 ^ (8 * a.length)
  | [], b => by simp [stream]
  | x :: a, b => by
    show x + 256 * stream (a ++ b) = x + 256 * stream a + stream b * 2 ^ (8 * (a.length + 1))
    rw [stream_append a b, show 8 * (a.length + 1) = 8 + 8 * a.length by omega, Nat.pow_add, Nat.mul_add, Nat.add_assoc, Nat.mul_left_comm (stream b)]
variable {w w' : Bits} {v n : Nat}
theorem Bits.Ok.lt (h : w.Ok) : w.all < 2 ^ w.at := by
  have a := stream_lt h.2
  have b : (w.c + 1) * 2 ^ (8 * w.out.length) ≤ 2 ^ w.nb * 2 ^ (8 * w.out.length) := Nat.mul_le_mul_right _ h.1
  rw [Nat.add_mul, Nat.one_mul] at b
  unfold Bits.all Bits.at; rw [Nat.pow_add, Nat.mul_comm (2 ^ _) (2 ^ w.nb)]; omega
theorem Bits.Added.all (h : w.Added w' v n) (k : w.Ok) : w'.Ok ∧ w'.at = w.at + n ∧ w'.all = put w.all w.at v n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨by rw [h2, h3]; exact put_lt k.1, by rw [h1]; exact k.2⟩, by unfold Bits.at; rw [h1, h2]; omega, ?_⟩
  unfold Bits.all Bits.at; rw [h1, h3]; unfold put
  rw [Nat.add_mul, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ w.nb), Nat.add_assoc]
theorem Bits.Moved.all (h : w.Moved w') (k : w.Ok) : w'.Ok ∧ w'.at = w.at ∧ w'.all = w.all := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, by rw [h1]; exact fun x hx => (List.mem_append.1 hx).elim (k.2 x) (h2 x)⟩, by unfold Bits.at; rw [h1, h3, List.length_append]; omega, ?_⟩
  · have := k.1
    rw [h3, h4, Nat.pow_add] at this
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) this)
  · unfold Bits.all; rw [h1, h4, stream_append, List.length_append, Nat.mul_add 8, Nat.pow_add, Nat.add_mul, Nat.mul_assoc w'.c, Nat.mul_comm (2 ^ (8 * l.length)) (2 ^ (8 * w.out.length)), Nat.add_assoc]
/-- `n` bits of `v` more, and some bits may move before and behind. -/
def Bits.Then (w : Bits) (v n : Nat) (w' : Bits) : Prop := ∃ a b, w.Moved a ∧ a.Added b v n ∧ b.Moved w'
theorem Bits.Then.all (h : w.Then v n w') (k : w.Ok) : w'.Ok ∧ w'.at = w.at + n ∧ w'.all = put w.all w.at v n := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨k1, a1, e1⟩ := h1.all k
  obtain ⟨k2, a2, e2⟩ := h2.all k1
  obtain ⟨k3, a3, e3⟩ := h3.all k2
  exact ⟨k3, by omega, by rw [e3, e2, e1, a1]⟩
/-- The bytes of a number, the lowest first. -/
def bytes (c : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => c % 256 :: bytes (c / 256) k
theorem bytes_length {c : Nat} : ∀ {k : Nat}, (bytes c k).length = k
  | 0 => rfl
  | k + 1 => by rw [bytes, List.length_cons, bytes_length]
theorem bytes_lt : ∀ {k c x : Nat}, x ∈ bytes c k → x < 256
  | 0, _, _, h => by cases h
  | k + 1, c, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact bytes_lt h
theorem bytes_stream : ∀ (k c : Nat), stream (bytes c k) + c / 2 ^ (8 * k) * 2 ^ (8 * k) = c
  | 0, c => by simp [bytes, stream]
  | k + 1, c => by
    have ih := bytes_stream k (c / 256)
    unfold bytes stream
    rw [Nat.div_div_eq_div_mul] at ih
    have e : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
    rw [e, Nat.mul_left_comm (c / _), Nat.add_assoc, ← Nat.mul_add, ih]; omega
/-- One more byte, behind them. -/
theorem bytes_snoc : ∀ (k c : Nat), bytes c (k + 1) = bytes c k ++ [c / 2 ^ (8 * k) % 256]
  | 0, c => by simp [bytes]
  | k + 1, c => by
    rw [bytes, bytes_snoc k (c / 256), bytes, List.cons_append, Nat.div_div_eq_div_mul]
    rw [show 256 * 2 ^ (8 * k) = 2 ^ (8 * (k + 1)) by rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]]
theorem Bits.moved_of {k : Nat} (hk : 8 * k ≤ w.nb) (h1 : w'.out = w.out ++ bytes w.c k) (h2 : w'.nb = w.nb - 8 * k) (h3 : w'.c = w.c / 2 ^ (8 * k)) : w.Moved w' :=
  ⟨_, h1, fun _ => bytes_lt, by rw [bytes_length]; omega, by rw [bytes_length, h3, bytes_stream]⟩
/-- The end: all bits that wait, in as many bytes as they need. -/
theorem Bits.Ok.aligned (k : w.Ok) {l : List Nat} (h : l = w.out ++ bytes w.c ((w.nb + 7) / 8)) : (∀ x ∈ l, x < 256) ∧ stream l = w.all ∧ l.length = (w.at + 7) / 8 := by
  subst h
  have z := bytes_stream ((w.nb + 7) / 8) w.c
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le k.1 (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mul, Nat.add_zero] at z
  exact ⟨fun x hx => (List.mem_append.1 hx).elim (k.2 x) bytes_lt, by rw [stream_append, z]; rfl, by rw [List.length_append, bytes_length]; unfold Bits.at; omega⟩
end Zstd.Written
