import TCB.Written
import Bridge.StreamFacts
/-! The stream that two encoder states write is one that two decoder states read back: `Written.Exact`. -/
namespace Zstd.Input
theorem below_congr {N M p : Nat} (h : N % 2 ^ p = M % 2 ^ p) : below N p = below M p := by
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have a := Nat.testBit_mod_two_pow N p (p - 1 - i)
  have b := Nat.testBit_mod_two_pow M p (p - 1 - i)
  rw [h] at a
  simpa [show p - 1 - i < p by omega] using a.symm.trans b
end Zstd.Input
namespace Zstd.Written
open Zstd.Input
open Zstd.Huff (stream start stream_byte stream_lt)
open Zstd.Fse (Cell cell cells first before symbol Valid)

/-- `v` in `n` bits behind the `p` bits of `N`. -/
def put (N p v n : Nat) : Nat := N + v % 2 ^ n * 2 ^ p
theorem put_lt {N p v n : Nat} (h : N < 2 ^ p) : put N p v n < 2 ^ (p + n) := by
  have := Nat.mod_lt v (Nat.two_pow_pos n)
  have : (v % 2 ^ n + 1) * 2 ^ p ≤ 2 ^ n * 2 ^ p := Nat.mul_le_mul_right _ this
  rw [Nat.add_mul, Nat.one_mul] at this
  unfold put; rw [Nat.pow_add, Nat.mul_comm (2 ^ p)]; omega
theorem put_below {N p v n : Nat} : below (put N p v n) p = below N p := below_congr (by unfold put; rw [Nat.add_mul_mod_self_right])
theorem put_value {N p v n : Nat} (h : N < 2 ^ p) : value n (below (put N p v n) (p + n)) = v % 2 ^ n := by
  rw [value_below (by omega), show p + n - n = p by omega]; unfold put
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos p), Nat.div_eq_of_lt h, Nat.zero_add, Nat.mod_mod]
theorem put_drop {N p v n : Nat} : (below (put N p v n) (p + n)).drop n = below N p := by
  rw [below_drop, show p + n - n = p by omega, put_below]
/-- **One symbol**: the state `s` gives some of its bits and goes on, and the other state is next. -/
theorem exact_push {L : Nat} {c : List Int} {T : Zstd.Enc.Table} (f : T.For L c) {s i a N p : Nat} {ws : List Nat} (hi : i < c.length) (h0 : c.getD i 0 ≠ 0) (s1 : 2 ^ L ≤ s) (s2 : s < 2 * 2 ^ L)
    (hN : N < 2 ^ p) (h : Exact (cell L c) a (s - 2 ^ L) (below N p) ws) :
    Exact (cell L c) (T.step s i - 2 ^ L) a (below (put N p s (T.out s i)) (p + T.out s i)) (i :: ws) := by
  obtain ⟨-, -, -, -, -, e1, e2, e3⟩ := f.1 i s hi h0 s1 s2
  have q := Exact.next (t := cell L c) (state := T.step s i - 2 ^ L) (other := a) (bs := below (put N p s (T.out s i)) (p + T.out s i)) (ws := ws)
    (by rw [e2, below_length]; omega) (by rw [e2, put_value hN, e3, put_drop]; exact h)
  rwa [e1] at q
/-- **The end**: both states and the mark. The first state is read first. -/
theorem exact_close {t : Nat → Cell} {L a b N p : Nat} {ws l : List Nat} (h : Exact t (a - 2 ^ L) (b - 2 ^ L) (below N p) ws) (hN : N < 2 ^ p) (a1 : 2 ^ L ≤ a) (a2 : a < 2 * 2 ^ L)
    (b1 : 2 ^ L ≤ b) (b2 : b < 2 * 2 ^ L) (hl : ∀ x ∈ l, x < 256) (e : stream l = put (put N p b L) (p + L) a L + 2 ^ (p + 2 * L)) (len : l.length = (p + 2 * L) / 8 + 1) :
    l.getLast?.getD 0 ≠ 0 ∧ (let bs := backward l; 2 * L ≤ bs.length ∧ Exact t (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) ws) := by
  have k1 := put_lt (v := b) (n := L) hN
  have k2 := put_lt (v := a) (n := L) k1
  rw [show p + L + L = p + 2 * L by omega] at k2
  generalize hP : p + 2 * L = P at *
  have big : 2 ^ P ≤ stream l := by omega
  have last : l.getLastD 0 = stream l / 2 ^ (8 * (P / 8)) := by
    have q := stream_byte hl (P / 8)
    have r := stream_lt hl
    rw [len, show 8 * (P / 8 + 1) = 8 * (P / 8) + 8 by omega, Nat.pow_add] at r
    rw [Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm]; exact r)] at q
    rw [q, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, len, Nat.add_sub_cancel]
  have lg : (stream l / 2 ^ (8 * (P / 8))).log2 = P - 8 * (P / 8) := by
    have s : 2 ^ P = 2 ^ (P - 8 * (P / 8)) * 2 ^ (8 * (P / 8)) := by rw [← Nat.pow_add]; congr 1; omega
    have lo : 2 ^ (P - 8 * (P / 8)) ≤ stream l / 2 ^ (8 * (P / 8)) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
    refine (Nat.log2_eq_iff (by have := Nat.two_pow_pos (P - 8 * (P / 8)); omega)).2 ⟨lo, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm]; omega
  have ne : l.getLastD 0 ≠ 0 := by
    rw [last]; intro z
    have := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 z
    have : 2 ^ (8 * (P / 8)) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have st : start l = P := by unfold start; rw [last, lg, len]; omega
  have bk : backward l = below (put (put N p b L) (p + L) a L) (p + L + L) := by
    rw [backward_eq hl ne, st, e, show p + L + L = P by omega]; exact below_congr (by rw [Nat.add_mod_right])
  have ma : a % 2 ^ L = a - 2 ^ L := by rw [Nat.mod_eq_sub_mod a1, Nat.mod_eq_of_lt (by omega)]
  have mb : b % 2 ^ L = b - 2 ^ L := by rw [Nat.mod_eq_sub_mod b1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [last_getD]; exact ne, ?_⟩
  dsimp only
  rw [bk, put_value k1, put_drop, put_value hN, ma, mb, show 2 * L = L + L by omega, ← List.drop_drop, put_drop, put_drop]
  exact ⟨by rw [below_length]; omega, h⟩
end Zstd.Written
