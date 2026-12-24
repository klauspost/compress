import Zstd.Call
import Zstd.Spec.Huff
/-! The arithmetic of huff0's bit container: a window of 64 bits of the stream, shifted left by the bits that are consumed. -/
namespace Zstd.Huff
open Zstd.Asm

/-- The 64 bits of `N` from byte `o` on. -/
def win (N o : Nat) : Nat := N / 2 ^ (8 * o) % W64
theorem win_lt (N o : Nat) : win N o < W64 := Nat.mod_lt _ (by decide)
theorem win_bit (N o i : Nat) : (win N o).testBit i = (decide (i < 64) && N.testBit (8 * o + i)) := by
  rw [win, show W64 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
/-- The container after `c` bits. -/
def cont (N o c : Nat) : Nat := win N o * 2 ^ c % W64
theorem cont_lt (N o c : Nat) : cont N o c < W64 := Nat.mod_lt _ (by decide)
theorem cont_bit (N o c i : Nat) : (cont N o c).testBit i = (decide (i < 64) && (decide (c ≤ i) && N.testBit (8 * o + (i - c)))) := by
  rw [cont, show W64 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, win_bit]
  by_cases h : i < 64 <;> by_cases h' : c ≤ i <;> simp [h, h']; omega

/-- Where `L` bits are left. -/
theorem peek_eq {N p L : Nat} (h : L ≤ p) : peek N p L = N / 2 ^ (p - L) % 2 ^ L := by
  rw [peek, show 2 ^ p = 2 ^ (p - L) * 2 ^ L by rw [← Nat.pow_add, Nat.sub_add_cancel h], Nat.mul_div_mul_right _ _ (Nat.two_pow_pos L)]
/-- The top `L` bits of the container are the next ones of the stream. -/
theorem cont_peek {N o c L : Nat} (h : c + L ≤ 64) : cont N o c / 2 ^ (64 - L) = peek N (8 * o + 64 - c) L := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_div_two_pow, cont_bit, peek_eq (by omega), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < L
  · rw [show 8 * o + (i + (64 - L) - c) = i + (8 * o + 64 - c - L) by omega]
    simp [hi, show i + (64 - L) < 64 by omega, show c ≤ i + (64 - L) by omega]
  · simp [hi, show ¬ i + (64 - L) < 64 by omega]
theorem cont_shift {N o c n : Nat} : cont N o c * 2 ^ n % W64 = cont N o (c + n) := by
  rw [cont, cont, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]

/-- The refill of the 1x loops: the whole bytes consumed come from the 8 bytes below the window. -/
theorem refill {N o c : Nat} (h : c < 64) (ho : 8 ≤ o) :
    cont N o c ||| win N (o - 8) / 2 / 2 ^ (63 - c / 8 * 8) * 2 ^ (c % 8) % W64 = cont N (o - c / 8) (c % 8) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.testBit_or, cont_bit, cont_bit, show W64 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, win_bit]
  by_cases h1 : i < 64
  · by_cases h2 : c ≤ i
    · simp [h1, h2, show c % 8 ≤ i by omega, show ¬ i - c % 8 + (63 - c / 8 * 8 + 1) < 64 by omega,
        show 8 * o + (i - c) = 8 * (o - c / 8) + (i - c % 8) by omega]
    · by_cases h3 : c % 8 ≤ i
      · simp [h1, h2, h3, show i - c % 8 + (63 - c / 8 * 8 + 1) < 64 by omega,
          show 8 * (o - 8) + (i - c % 8 + (63 - c / 8 * 8 + 1)) = 8 * (o - c / 8) + (i - c % 8) by omega]
      · simp [h2, h3]
  · simp [h1]
/-! The 4x loops do not count the bits consumed. They keep a one bit, the sentinel, just below the bits that are left. -/
/-- The container after `c` bits, with its sentinel. -/
def scont (N o c : Nat) : Nat := (win N o ||| 1) * 2 ^ c % W64
theorem scont_lt (N o c : Nat) : scont N o c < W64 := Nat.mod_lt _ (by decide)
theorem scont_bit (N o c i : Nat) : (scont N o c).testBit i = (decide (i < 64) && (decide (c ≤ i) && (N.testBit (8 * o + (i - c)) || decide (i = c)))) := by
  rw [scont, show W64 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_or, win_bit,
    show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  by_cases h : i < 64 <;> by_cases h' : c ≤ i <;> by_cases e : i = c <;>
    simp [h, h', e, show i - c < 64 ↔ i < 64 + c by omega] <;> try omega
  · simp only [show ¬ 0 = i - c by omega, decide_false, Bool.or_false]; simp; omega
theorem scont_peek {N o c L : Nat} (h : c + L < 64) : scont N o c / 2 ^ (64 - L) = peek N (8 * o + 64 - c) L := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_div_two_pow, scont_bit, peek_eq (by omega), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < L
  · rw [show 8 * o + (i + (64 - L) - c) = i + (8 * o + 64 - c - L) by omega]
    simp [hi, show i + (64 - L) < 64 by omega, show c ≤ i + (64 - L) by omega, show ¬ i + (64 - L) = c by omega]
  · simp [hi, show ¬ i + (64 - L) < 64 by omega]
theorem scont_shift {N o c n : Nat} : scont N o c * 2 ^ n % W64 = scont N o (c + n) := by
  rw [scont, scont, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]
/-- The sentinel goes in with `BTS`. -/
theorem scont_start {N o c : Nat} : cont N o c ||| 2 ^ c % W64 = scont N o c := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, cont_bit, scont_bit, show W64 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  by_cases h : i < 64 <;> by_cases h' : c ≤ i <;> by_cases e : c = i <;> simp [h, h', e] <;> omega
/-- The number of zero bits below it is how many bits are consumed. -/
theorem ctz_scont {N o c : Nat} (h : c < 64) : ctz (scont N o c) = c := by
  have b : (scont N o c).testBit c = true := by rw [scont_bit]; simp [h]
  have e : (BitVec.ofNat 64 (scont N o c)).toNat = scont N o c := Nat.mod_eq_of_lt (scont_lt ..)
  have z : BitVec.ofNat 64 (scont N o c) ≠ 0 := fun q => by rw [q] at e; rw [← e] at b; simp at b
  rw [ctz, BitVec.toNat_ctz_of_ne_zero z, e]
  exact Nat.trailingZeros_eq_of_testBit b fun j hj => by rw [scont_bit]; simp [show ¬ c ≤ j by omega]

/-- Eight bytes of a longer number. -/
theorem le_split (m : Nat → Byte) (a n k : Nat) : le m a (n + k) = le m a n + 256 ^ n * le m (a + n) k := by
  induction n generalizing a with
  | zero => simp [le_zero, le_succ]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]; simp only [le_zero, le_succ]
    rw [ih, show a + 1 + n = a + (n + 1) by omega, Nat.pow_succ, Nat.mul_add, Nat.mul_comm (256 ^ n) 256, Nat.mul_assoc]; omega
theorem le_win {m : Nat → Byte} {a n o : Nat} (h : o + 8 ≤ n) : le m (a + o) 8 = win (le m a n) o := by
  obtain ⟨k, rfl⟩ : ∃ k, n = o + (8 + k) := ⟨n - o - 8, by omega⟩
  have l := le_lt m a o; have l8 := le_lt8 m (a + o)
  rw [le_split m a o, le_split m (a + o) 8, win, Nat.pow_mul, show 2 ^ 8 = 256 from rfl,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt l, Nat.zero_add, show 256 ^ 8 = W64 from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt l8]
theorem win_at {mem : VG.Mem} {a : VG.Addr} {n o : Nat} (h : o + 8 ≤ n) : (mem.readW (a + BitVec.ofNat 64 o) 64).toNat = win (mem.read a n).toNat o := by
  rw [at64, le_win h, flat_read]
theorem cont_at {mem : VG.Mem} {a : VG.Addr} {n o c : Nat} (h : o + 8 ≤ n) : (mem.readW (a + BitVec.ofNat 64 o) 64 <<< c).toNat = cont (mem.read a n).toNat o c := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, win_at h]; rfl

/-- The codes of a group fit in the container. -/
theorem fits {T : Table} {z : Z} (h : T.L ≤ z.log) {j : Nat} (hj : j < z.n) : j * T.L + T.L ≤ 56 := by
  have : (j + 1) * T.L ≤ z.n * z.log := Nat.mul_le_mul hj h
  rw [Nat.succ_mul] at this
  have : z.n * z.log ≤ 56 := by cases z <;> decide
  omega
end Zstd.Huff
