import Bridge.NumInt
import Bridge.Split
import Bridge.WrittenShare
/-! `normalizeCount` and `normalizeCount2` of fse and of zstd are the same code: here are the steps of `WrittenShare.lean` in Go's numbers, for both. They are about the arrays themselves:
`cnt` has the counts, and stays as it is, and `nm` has the probabilities. `len` is `symbolLen`, `l` the log of the table, and `N` the sum of the counts. -/
open Go2Lean Zstd.Written Zstd.Fse
namespace Bridge.Sharing
/-! ### What the code calculates, as go2lean has it -/
/-- Go's `1 << tableLog`, `total >> tableLog` and `(total * 3) >> (tableLog + 1)`. -/
local macro "size(" l:term ")" : term => `((if UInt8.toNat $l < 32 then (1 : UInt32) <<< UInt32.ofNat (UInt8.toNat $l) else 0))
local macro "low(" l:term "," a:term ")" : term => `((if UInt8.toNat $l < 32 then (conv ($a : Int64) : UInt32) >>> UInt32.ofNat (UInt8.toNat $l) else 0))
local macro "one(" l:term "," a:term ")" : term => `((if UInt8.toNat ($l + 1) < 32 then ((conv ($a : Int64) : UInt32) * 3) >>> UInt32.ofNat (UInt8.toNat ($l + 1)) else 0))
/-- Go's `1 << vStepLog`, `mid`, `rStep`, and `t >> vStepLog` as a number of 32 bits. -/
local macro "wide(" l:term ")" : term => `((if (62 - (conv ($l : UInt8) : UInt64)).toNat < 64 then (1 : UInt64) <<< UInt64.ofNat (62 - (conv ($l : UInt8) : UInt64)).toNat else 0))
local macro "mid(" l:term ")" : term => `(((if (62 - (conv ($l : UInt8) : UInt64) - 1).toNat < 64 then (1 : UInt64) <<< UInt64.ofNat (62 - (conv ($l : UInt8) : UInt64) - 1).toNat else 0) - 1))
local macro "step(" l:term "," d:term "," t:term ")" : term => `(((wide($l) * (conv ($d : UInt32) : UInt64) + mid($l)) / (conv ($t : UInt32) : UInt64)))
local macro "part(" l:term "," t:term ")" : term => `((conv (if (62 - (conv ($l : UInt8) : UInt64)).toNat < 64 then ($t : UInt64) >>> UInt64.ofNat (62 - (conv ($l : UInt8) : UInt64)).toNat else 0) : UInt32))
/-- In `normalizeCount`: `lowThreshold`, and the share of a symbol that counts `c`, before it is rounded. -/
local macro "least(" l:term "," a:term ")" : term => `((conv (if UInt8.toNat $l < 64 then ($a : Int64) >>> Int64.ofNat (UInt8.toNat $l) else if ($a : Int64) < 0 then -1 else 0) : UInt32))
local macro "share(" l:term "," a:term "," c:term ")" : term => `((conv (if (62 - (conv ($l : UInt8) : UInt64)).toNat < 64 then ((conv ($c : UInt32) : UInt64) * ((4611686018427387904 : UInt64) / (conv ($a : Int64) : UInt64))) >>> UInt64.ofNat (62 - (conv ($l : UInt8) : UInt64)).toNat else 0) : Int16))

/-! ### What the loops keep -/
/-- The counts are those of `N` values, and there are fewer values than cells, or at most half as many symbols. -/
def Tally (cnt : Slice UInt32) (len : UInt16) (l : UInt8) (N : Nat) : Prop :=
  cnt.data.size = 256 ∧ 1 ≤ len.toNat ∧ len.toNat ≤ 53 ∧ 5 ≤ l.toNat ∧ l.toNat ≤ 9 ∧ 1 ≤ N ∧ N ≤ 2 ^ 17 ∧ upto (ct cnt) len.toNat = N ∧ (N < 2 ^ l.toNat ∨ 2 * len.toNat ≤ 2 ^ l.toNat)
/-- `x` has the counts of the symbols, which a loop goes over. -/
def Heads (cnt : Slice UInt32) (len : UInt16) (x : Slice UInt32) : Prop := x.data.size = len.toNat ∧ ∀ k : Nat, k < x.data.size → x.data[k]! = cnt.data[k]!
/-- The loop of `normalizeCount`: the first `i` symbols have their probabilities. `st` cells are left, and symbol `big` has the most, `lp`. -/
def FirstAt (cnt : Slice UInt32) (l : UInt8) (nm : Slice Int16) (N : Nat) (i : Int64) (st : Int16) (big : Int64) (lp : Int16) : Prop :=
  First l.toNat N (ct cnt) (pb nm) i.toInt.toNat st.toInt big.toInt.toNat lp.toInt ∧ 0 ≤ big.toInt
/-- The first loop of `normalizeCount2`: the first `i` symbols have one cell if they count at most `one`, and the others wait. The first have `dist` cells, and all others count `tot`. -/
def RareAt (cnt : Slice UInt32) (l : UInt8) (nm : Slice Int16) (N : Nat) (i : Int64) (dist tot one : UInt32) : Prop :=
  Rare N one.toNat (ct cnt) (pb nm) i.toInt.toNat dist.toNat tot.toNat ∧ Sifted l.toNat N one.toNat (ct cnt) (pb nm) i.toInt.toNat
/-- `dist` cells are given, and those that wait count `tot`. -/
def Waiting (cnt : Slice UInt32) (len : UInt16) (l : UInt8) (nm : Slice Int16) (N : Nat) (dist tot : UInt32) : Prop :=
  Half len.toNat (ct cnt) (pb nm) dist.toNat tot.toNat ∧ (∀ j, j < len.toNat → pb nm j = -1 → ct cnt j ≤ N / 2 ^ l.toNat) ∧ tot.toNat ≤ N
/-- The second loop: of the first `i` symbols, only those that count more than `two` wait. -/
def SecondAt (cnt : Slice UInt32) (len : UInt16) (l : UInt8) (nm : Slice Int16) (N : Nat) (i : Int64) (dist tot two : UInt32) : Prop :=
  Waiting cnt len l nm N dist tot ∧ 2 * used (ct cnt) len.toNat ≤ 2 ^ l.toNat ∧
    ∃ d t, t ≤ N ∧ two.toNat = t * 3 / ((2 ^ l.toNat - d) * 2) ∧ Second (N * 3 / 2 ^ (l.toNat + 1)) two.toNat (ct cnt) (pb nm) i.toInt.toNat len.toNat d t dist.toNat tot.toNat
/-- And what counts after it: each that waits counts enough for a cell. -/
def Ready (cnt : Slice UInt32) (len : UInt16) (l : UInt8) (nm : Slice Int16) (N : Nat) (dist tot : UInt32) : Prop :=
  Waiting cnt len l nm N dist tot ∧ Fair l.toNat len.toNat (ct cnt) (pb nm) dist.toNat tot.toNat
/-- The last loop: no symbol of the first `i` waits. Those that waited have cells for `t`, less `mid`. -/
def RestAt (cnt : Slice UInt32) (len : UInt16) (l : UInt8) (nm : Slice Int16) (i : Int64) (dist tot : UInt32) (mid step t : UInt64) : Prop :=
  Rest len.toNat (62 - l.toNat) dist.toNat tot.toNat mid.toNat step.toNat (ct cnt) (pb nm) i.toInt.toNat t.toNat ∧ Fair l.toNat len.toNat (ct cnt) (pb nm) dist.toNat tot.toNat
/-- If none waits: `left` cells go in turns to the symbols that have some, and it is the turn of symbol `i`. -/
def RoundAt (cnt : Slice UInt32) (len : UInt16) (l : UInt8) (nm : Slice Int16) (i left : UInt32) : Prop := Round l.toNat len.toNat (ct cnt) (pb nm) left.toNat ∧ i.toNat < len.toNat
/-- How many symbols are passed over until one gets a cell. -/
def gap (p : Nat → Int) (n i : Nat) : Nat := (List.range n).findIdx fun k => 0 < p ((i + k) % n)
/-- What gets smaller in that loop. -/
def turns (len : UInt16) (nm : Slice Int16) (i left : UInt32) : Int := ((left.toNat * (len.toNat + 1) + gap (pb nm) len.toNat i.toNat : Nat) : Int)

variable {cnt x : Slice UInt32} {nm ns : Slice Int16} {len : UInt16} {l : UInt8} {N : Nat} {a i big : Int64} {dist tot one two left : UInt32} {st p lp : Int16}
/-! ### Numbers -/
theorem conv_count {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 4294967296) : (conv x : UInt32).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem shr32n (x : UInt32) (n : Nat) (h : n < 32) : (x >>> UInt32.ofNat n).toNat = x.toNat / 2 ^ n := by
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
theorem sub32 {a b : UInt32} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 h)
theorem next32 (h : dist.toNat ≤ 65536) : (dist + 1).toNat = dist.toNat + 1 := by rw [UInt32.toNat_add]; show (_ + 1) % 2 ^ 32 = _; omega
theorem conv64_32 (x : UInt64) : (conv x : UInt32).toNat = x.toNat % 4294967296 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
theorem conv_count64 {x : Int64} (h0 : 0 ≤ x.toInt) : (conv x : UInt64).toNat = x.toInt.toNat := by
  have := x.toInt_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem conv64_16i {x : UInt64} (h : x.toNat < 32768) : (conv x : Int16).toInt = x.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int16.toInt_ofInt_of_le] <;> simp <;> omega
theorem shr64i {k : Nat} (x : Int64) (h : ((Int64.ofNat k).toBitVec.smod 64).toNat = k) : (x >>> Int64.ofNat k).toInt = x.toInt / 2 ^ k := by
  show (x.toBitVec.sshiftRight' _).toInt = _
  rw [BitVec.toInt_sshiftRight', h, Int.shiftRight_eq_div_pow]; rfl
theorem half16 (x : Int16) : (x >>> 1).toInt = x.toInt / 2 := by
  show (x.toBitVec.sshiftRight' _).toInt = _
  rw [BitVec.toInt_sshiftRight', show ((1 : Int16).toBitVec.smod 16).toNat = 1 by decide, Int.shiftRight_eq_div_pow]; rfl
/-- The log is one of five. -/
theorem Tally.log (t : Tally cnt len l N) : l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by
  obtain ⟨-, -, -, a, b, -⟩ := t
  have : l.toNat = 5 ∨ l.toNat = 6 ∨ l.toNat = 7 ∨ l.toNat = 8 ∨ l.toNat = 9 := by omega
  rcases this with e | e | e | e | e
  · exact Or.inl (UInt8.toNat_inj.1 e)
  · exact Or.inr (Or.inl (UInt8.toNat_inj.1 e))
  · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.1 e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.1 e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.1 e))))
theorem Tally.size (t : Tally cnt len l N) : size(l).toNat = 2 ^ l.toNat ∧ 32 ≤ 2 ^ l.toNat ∧ 2 ^ l.toNat ≤ 512 := by
  rcases t.log with rfl | rfl | rfl | rfl | rfl <;> decide
theorem Tally.nums (t : Tally cnt len l N) : cnt.data.size = 256 ∧ 1 ≤ len.toNat ∧ len.toNat ≤ 53 ∧ 5 ≤ l.toNat ∧ l.toNat ≤ 9 ∧ 1 ≤ N ∧ N ≤ 131072 := by
  obtain ⟨a, b, c, d, e, f, g, -⟩ := t; exact ⟨a, b, c, d, e, f, g⟩
theorem Tally.sum (t : Tally cnt len l N) : upto (ct cnt) len.toNat = N := t.2.2.2.2.2.2.2.1
/-- There are more cells than symbols that are used. -/
theorem Tally.used (t : Tally cnt len l N) : used (ct cnt) len.toNat < 2 ^ l.toNat := by
  have a := used_le (f := ct cnt) (n := len.toNat)
  have b := used_count (f := ct cnt) (n := len.toNat)
  have := t.sum; have := t.size; have := t.2.2.2.2.2.2.2.2; omega
theorem remain_nat (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) : (conv a : UInt32).toNat = N ∧ (conv a : UInt64).toNat = N := by
  have := t.nums
  exact ⟨by rw [conv_count (by omega) (by omega), ha]; rfl, by rw [conv_count64 (by omega), ha]; rfl⟩
theorem low_nat (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) : low(l, a).toNat = N / 2 ^ l.toNat := by
  have := t.nums
  rw [ite_eq_left (by omega), shr32n _ _ (by omega), (remain_nat t ha).1]
theorem one_nat (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) : one(l, a).toNat = N * 3 / 2 ^ (l.toNat + 1) := by
  have := t.nums
  have e : (l + 1).toNat = l.toNat + 1 := by rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
  rw [e, ite_eq_left (by omega), shr32n _ _ (by omega), UInt32.toNat_mul, (remain_nat t ha).1, show (3 : UInt32).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
theorem low_one (N L : Nat) : N / 2 ^ L ≤ N * 3 / 2 ^ (L + 1) := by
  refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 ?_
  have := Nat.div_mul_le_self N (2 ^ L)
  rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

/-! ### Loops over the counts -/
theorem ended (h : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) : i.toInt.toNat = x.data.size := by
  rw [Int64.lt_iff_toInt_lt] at h; omega
theorem Heads.at (H : Heads cnt len x) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) :
    (x.data[i.toInt.toNat]!).toNat = ct cnt i.toInt.toNat ∧ i.toInt.toNat < len.toNat ∧ (i + 1).toInt.toNat = i.toInt.toNat + 1 := by
  have n := next_lt h
  rw [Int64.lt_iff_toInt_lt] at h
  have q : i.toInt.toNat < x.data.size := by omega
  exact ⟨by rw [H.2 _ q], by rw [← H.1]; exact q, by omega⟩
/-- The index is inside the probabilities. -/
theorem at_norm (t : Tally cnt len l N) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (z : nm.data.size = 256) : i.toInt < (nm.data.size : Int) := by
  have := (H.at h h0 h2).2.1
  have := t.nums; omega
theorem Tally.le (t : Tally cnt len l N) {j : Nat} (h : j < len.toNat) : ct cnt j ≤ N ∧ upto (ct cnt) j + ct cnt j ≤ N := by
  have mono : ∀ {m n : Nat}, m ≤ n → upto (ct cnt) m ≤ upto (ct cnt) n := fun {m n} h => by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [upto]; omega
  have s := t.sum
  have := mono (show j + 1 ≤ len.toNat by omega)
  rw [upto] at this; omega
theorem put_other (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then p else nm.data[k]!) : (∀ j, j ≠ i.toInt.toNat → pb ns j = pb nm j) ∧ pb ns i.toInt.toNat = p.toInt :=
  ⟨fun j hj => by unfold pb; rw [g, ite_eq_right hj], by unfold pb; rw [g, ite_eq_left rfl]⟩

/-! ### The first loop of `normalizeCount2`: rare symbols get a cell -/
theorem rare_start (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) : RareAt cnt l nm N 0 0 (conv a) one := by
  refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  rw [(remain_nat t ha).1]; exact Rare.start
/-- A symbol of the first loop. -/
theorem rare_step (t : Tally cnt len l N) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (r : RareAt cnt l nm N i dist tot one)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then p else nm.data[k]!) {dist' tot' : UInt32}
    (hp : p = 0 ∧ x.data[i.toInt.toNat]! = 0 ∧ dist' = dist ∧ tot' = tot ∨ (p = -1 ∧ (x.data[i.toInt.toNat]!).toNat ≤ N / 2 ^ l.toNat ∨ p = 1) ∧ ¬ x.data[i.toInt.toNat]! = 0 ∧ x.data[i.toInt.toNat]! ≤ one ∧ dist' = dist + 1 ∧ tot' = tot - x.data[i.toInt.toNat]! ∨
      p = -2 ∧ ¬ x.data[i.toInt.toNat]! = 0 ∧ ¬ x.data[i.toInt.toNat]! ≤ one ∧ dist' = dist ∧ tot' = tot) : RareAt cnt l ns N (i + 1) dist' tot' one := by
  obtain ⟨c, q, nx⟩ := H.at h h0 h2
  obtain ⟨g1, g2⟩ := put_other g
  have n := t.nums
  have sm := (t.le q).2
  obtain ⟨r, r'⟩ := r
  have few : dist.toNat ≤ 53 := by
    have := upto_le (n := i.toInt.toNat) (f := fun j => cells (pb nm j)) (m := 1) fun j hj => by have := r.each j hj; show cells (pb nm j) ≤ 1; unfold cells; split <;> omega
    have := r.cells; omega
  have w := waits_had (f := ct cnt) (p := pb nm) i.toInt.toNat
  have hc := r.count
  have zero : x.data[i.toInt.toNat]! = 0 ↔ ct cnt i.toInt.toNat = 0 := by rw [← c]; exact UInt32.toNat_inj.symm
  unfold RareAt
  rw [nx]
  refine ⟨r.step g1 sm ?_, r'.step g1 (fun e => ?_) fun e => ?_⟩
  · simp only [g2]
    rcases hp with ⟨rfl, y, rfl, rfl⟩ | ⟨p1, y, o, rfl, rfl⟩ | ⟨rfl, y, -, rfl, rfl⟩
    · exact Or.inl ⟨rfl, zero.1 y, rfl, rfl⟩
    · have o := UInt32.le_iff_toNat_le.1 o
      refine Or.inr (Or.inl ⟨by rcases p1 with ⟨rfl, -⟩ | rfl; exact Or.inl rfl; exact Or.inr rfl, mt zero.2 y, by omega, next32 (by omega), ?_⟩)
      rw [sub32 (by omega), c]
    · exact Or.inr (Or.inr ⟨rfl, mt zero.2 y, rfl, rfl⟩)
  · rw [g2] at e
    rcases hp with ⟨rfl, -⟩ | ⟨⟨rfl, -⟩ | rfl, -⟩ | ⟨rfl, -, o, -⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · rw [← c]; exact Nat.lt_of_not_le (mt UInt32.le_iff_toNat_le.2 o)
  · rw [g2] at e
    rcases hp with ⟨rfl, -⟩ | ⟨⟨rfl, o⟩ | rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd e (by decide)
    · rw [← c]; exact o
    · exact absurd e (by decide)
    · exact absurd e (by decide)
theorem rare_none (t : Tally cnt len l N) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (r : RareAt cnt l nm N i dist tot one)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 0 else nm.data[k]!) (z : x.data[i.toInt.toNat]! = 0) : RareAt cnt l ns N (i + 1) dist tot one :=
  rare_step t h h0 h2 H r g (Or.inl ⟨rfl, z, rfl, rfl⟩)
theorem rare_low (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x)
    (r : RareAt cnt l nm N i dist tot one(l, a)) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then -1 else nm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0)
    (o : x.data[i.toInt.toNat]! ≤ low(l, a)) : RareAt cnt l ns N (i + 1) (dist + 1) (tot - x.data[i.toInt.toNat]!) one(l, a) := by
  have o := UInt32.le_iff_toNat_le.1 o
  rw [low_nat t ha] at o
  exact rare_step t h h0 h2 H r g (Or.inr (Or.inl ⟨Or.inl ⟨rfl, o⟩, z, UInt32.le_iff_toNat_le.2 (Nat.le_trans o (by rw [one_nat t ha]; exact low_one _ _)), rfl, rfl⟩))
theorem rare_one (t : Tally cnt len l N) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (r : RareAt cnt l nm N i dist tot one)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 1 else nm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (o : x.data[i.toInt.toNat]! ≤ one) : RareAt cnt l ns N (i + 1) (dist + 1) (tot - x.data[i.toInt.toNat]!) one :=
  rare_step t h h0 h2 H r g (Or.inr (Or.inl ⟨Or.inr rfl, z, o, rfl, rfl⟩))
theorem rare_wait (t : Tally cnt len l N) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (r : RareAt cnt l nm N i dist tot one)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then -2 else nm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (o : ¬ x.data[i.toInt.toNat]! ≤ one) : RareAt cnt l ns N (i + 1) dist tot one :=
  rare_step t h h0 h2 H r g (Or.inr (Or.inr ⟨rfl, z, o, rfl, rfl⟩))
theorem wait_of (t : Tally cnt len l N) (r : RareAt cnt l nm N i dist tot one) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) :
    Waiting cnt len l nm N dist tot ∧ Sifted l.toNat N one.toNat (ct cnt) (pb nm) len.toNat ∧ Rare N one.toNat (ct cnt) (pb nm) len.toNat dist.toNat tot.toNat := by
  obtain ⟨r, s⟩ := r
  rw [ended h3 h1 h2, H.1] at r s
  exact ⟨⟨r.half t.sum, fun j hj => (s j hj).2, by have := r.less; omega⟩, s, r⟩
/-- What the numbers are when some may wait. -/
theorem Waiting.nums (t : Tally cnt len l N) (h : Waiting cnt len l nm N dist tot) : dist.toNat ≤ len.toNat ∧ dist.toNat < 2 ^ l.toNat ∧ tot.toNat ≤ 131072 ∧ (size(l) - dist).toNat = 2 ^ l.toNat - dist.toNat ∧ 1 ≤ (size(l) - dist).toNat ∧ (size(l) - dist).toNat ≤ 512 := by
  obtain ⟨h, -, b⟩ := h
  have f := h.few; have u := h.used; have v := t.used; have n := t.nums; have z := t.size
  have s := sub32 (a := size(l)) (b := dist) (by omega)
  refine ⟨f, by omega, by omega, by omega, by omega, by omega⟩
theorem left_ne (t : Tally cnt len l N) (h : Waiting cnt len l nm N dist tot) : ¬ size(l) - dist = 0 ∧ ¬ (size(l) - dist) * 2 = 0 ∧ ((size(l) - dist) * 2).toNat = (2 ^ l.toNat - dist.toNat) * 2 := by
  obtain ⟨-, -, -, a, b, c⟩ := h.nums t
  generalize size(l) - dist = left at *
  have e : (left * 2).toNat = left.toNat * 2 := by rw [UInt32.toNat_mul]; show _ * 2 % 2 ^ 32 = _; omega
  refine ⟨fun q => ?_, fun q => ?_, by rw [e, a]⟩
  · rw [q] at b; exact absurd b (by decide)
  · rw [q] at e; change 0 = _ at e; omega
/-- Without the second loop. -/
theorem ready_of (t : Tally cnt len l N) (r : RareAt cnt l nm N i dist tot one) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x)
    (c : ¬ one < tot / (size(l) - dist)) : Ready cnt len l nm N dist tot := by
  obtain ⟨w, s, -⟩ := wait_of t r h3 h1 h2 H
  have n := w.nums t
  refine ⟨w, s.fair n.2.1 fun q => c ?_⟩
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_div, n.2.2.2.1]; exact q

/-! ### The second loop: more symbols get a single cell -/
theorem second_start (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) (r : RareAt cnt l nm N i dist tot one(l, a)) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt)
    (H : Heads cnt len x) (c : one(l, a) < tot / (size(l) - dist)) : SecondAt cnt len l nm N 0 dist tot (tot * 3 / ((size(l) - dist) * 2)) := by
  obtain ⟨w, s, r⟩ := wait_of t r h3 h1 h2 H
  have n := w.nums t
  have c := UInt32.lt_iff_toNat_lt.1 c
  rw [UInt32.toNat_div, n.2.2.2.1] at c
  rw [one_nat t ha] at s
  refine ⟨w, ?_, dist.toNat, tot.toNat, w.2.2, ?_, s.second⟩
  · rcases t.2.2.2.2.2.2.2.2 with q | q
    · have := r.no_second q; omega
    · have := used_le (f := ct cnt) (n := len.toNat); omega
  · rw [UInt32.toNat_div, (left_ne t w).2.2, UInt32.toNat_mul, show (3 : UInt32).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
theorem second_skip (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (s : SecondAt cnt len l nm N i dist tot two)
    (c : ¬ (nm.data[i.toInt.toNat]! = -2 ∧ x.data[i.toInt.toNat]! ≤ two)) : SecondAt cnt len l nm N (i + 1) dist tot two := by
  obtain ⟨e, -, nx⟩ := H.at h h0 h2
  obtain ⟨w, u, d, t, a, b, s⟩ := s
  refine ⟨w, u, d, t, a, b, ?_⟩
  rw [nx]
  refine s.skip fun q => ?_
  have q : nm.data[i.toInt.toNat]! = -2 := Int16.toInt_inj.1 q
  rw [← e]; exact Nat.lt_of_not_le fun y => c ⟨q, UInt32.le_iff_toNat_le.2 y⟩
theorem second_take (t : Tally cnt len l N) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (s : SecondAt cnt len l nm N i dist tot two)
    (hp : nm.data[i.toInt.toNat]! = -2) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 1 else nm.data[k]!) : SecondAt cnt len l ns N (i + 1) (dist + 1) (tot - x.data[i.toInt.toNat]!) two := by
  obtain ⟨e, q, nx⟩ := H.at h h0 h2
  obtain ⟨g1, g2⟩ := put_other g
  obtain ⟨w, u, d, t', a, b, s⟩ := s
  have n := w.nums t; have m := t.nums
  have hp : pb nm i.toInt.toNat = -2 := by unfold pb; rw [hp]; rfl
  obtain ⟨y1, y2⟩ := w.1.single q hp g1 g2
  have e1 := next32 (dist := dist) (by omega)
  have e2 : (tot - x.data[i.toInt.toNat]!).toNat = tot.toNat - ct cnt i.toInt.toNat := by rw [sub32 (by omega), e]
  refine ⟨⟨by rw [e1, e2]; exact y1, fun j hj z => ?_, by have := w.2.2; omega⟩, u, d, t', a, b, ?_⟩
  · by_cases o : j = i.toInt.toNat
    · subst o; rw [g2] at z; exact absurd z (by decide)
    · rw [g1 j o] at z; exact w.2.1 j hj z
  · rw [nx, e1, e2]; exact s.take q hp g1 g2 y2
theorem ready_second (s : SecondAt cnt len l nm N i dist tot two) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) : Ready cnt len l nm N dist tot := by
  obtain ⟨w, u, d, t, a, b, s⟩ := s
  rw [ended h3 h1 h2, H.1] at s
  exact ⟨w, s.fair w.1 u a rfl b⟩
/-- Not every symbol has a single cell, whatever `distributed == symbolLen + 1` was meant to find. -/
theorem poor (t : Tally cnt len l N) (h : Ready cnt len l nm N (conv len + 1) tot) : False := by
  have n := h.1.nums t; have := t.nums
  have c : (conv len : UInt32).toNat = len.toNat := by
    have := len.toNat_lt; show (UInt32.ofInt (len.toNat : Int)).toNat = _; simp [UInt32.ofInt]; omega
  have : ((conv len : UInt32) + 1).toNat = len.toNat + 1 := by rw [next32 (by omega), c]
  omega

/-! ### The last loop: the others share what is left -/
theorem mid_nat (t : Tally cnt len l N) : mid(l).toNat = 2 ^ (62 - l.toNat - 1) - 1 ∧ wide(l).toNat = 2 ^ (62 - l.toNat) ∧ (62 - (conv l : UInt64)).toNat = 62 - l.toNat := by
  rcases t.log with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
/-- The numbers of the last loop. -/
theorem scale_of (t : Tally cnt len l N) (h : Waiting cnt len l nm N dist tot) (h0 : ¬ tot = 0) : 0 < tot.toNat ∧ step(l, size(l) - dist, tot).toNat = (2 ^ (62 - l.toNat) * (2 ^ l.toNat - dist.toNat) + mid(l).toNat) / tot.toNat ∧
    tot.toNat ≤ mid(l).toNat ∧ (mid(l).toNat + step(l, size(l) - dist, tot).toNat * tot.toNat) / 2 ^ (62 - l.toNat) = 2 ^ l.toNat - dist.toNat ∧ mid(l).toNat + step(l, size(l) - dist, tot).toNat * tot.toNat < 2 ^ 63 ∧ mid(l).toNat < 2 ^ (62 - l.toNat) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.nums t
  obtain ⟨m, w, -⟩ := mid_nat t
  have h0 : 0 < tot.toNat := Nat.pos_of_ne_zero fun q => h0 (UInt32.toNat_inj.1 q)
  have z := t.size
  have big : 2 ^ (62 - l.toNat) * (2 ^ l.toNat - dist.toNat) ≤ 2 ^ 62 := by
    have n := t.nums
    have := Nat.mul_le_mul_left (2 ^ (62 - l.toNat)) (Nat.sub_le (2 ^ l.toNat) dist.toNat)
    rwa [← Nat.pow_add, show 62 - l.toNat + l.toNat = 62 by omega] at this
  have m1 : 2 ^ 51 ≤ mid(l).toNat ∧ mid(l).toNat ≤ 2 ^ 56 := by rw [m]; rcases t.log with rfl | rfl | rfl | rfl | rfl <;> decide
  have st : step(l, size(l) - dist, tot).toNat = (2 ^ (62 - l.toNat) * (2 ^ l.toNat - dist.toNat) + mid(l).toNat) / tot.toNat := by
    rw [UInt64.toNat_div, conv32_64, UInt64.toNat_add, UInt64.toNat_mul, conv32_64, w, n4]
    congr 1
    generalize 2 ^ (62 - l.toNat) * (2 ^ l.toNat - dist.toNat) = y at *
    omega
  have b : tot.toNat ≤ mid(l).toNat := by omega
  obtain ⟨p, q, r⟩ := scale h0 m (by have := t.nums; omega) st b
  refine ⟨h0, st, b, p, Nat.lt_of_le_of_lt q ?_, r⟩
  omega
theorem rest_start (t : Tally cnt len l N) (h : Ready cnt len l nm N dist tot) (h0 : ¬ tot = 0) : RestAt cnt len l nm 0 dist tot mid(l) step(l, size(l) - dist, tot) mid(l) :=
  ⟨h.1.1.rest (scale_of t h.1 h0).2.2.2.2.2, h.2⟩
variable {m r s : UInt64}
theorem rest_skip (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (R : RestAt cnt len l nm i dist tot m r s) (hp : ¬ nm.data[i.toInt.toNat]! = -2) : RestAt cnt len l nm (i + 1) dist tot m r s := by
  unfold RestAt
  rw [(H.at h h0 h2).2.2]; exact ⟨R.1.skip fun q => hp (Int16.toInt_inj.1 q), R.2⟩
/-- What `weight` is: nothing is cut off, and it is not 0. -/
theorem weight_of {nm0 : Slice Int16} (t : Tally cnt len l N) (E : Ready cnt len l nm0 N dist tot) (n0 : ¬ tot = 0) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt)
    (H : Heads cnt len x) (R : RestAt cnt len l nm i dist tot mid(l) step(l, size(l) - dist, tot) s) (hp : nm.data[i.toInt.toNat]! = -2) :
    (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(l, size(l) - dist, tot)).toNat = s.toNat + ct cnt i.toInt.toNat * step(l, size(l) - dist, tot).toNat ∧
      (part(l, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(l, size(l) - dist, tot))) - part(l, s)).toNat =
        (s.toNat + ct cnt i.toInt.toNat * step(l, size(l) - dist, tot).toNat) / 2 ^ (62 - l.toNat) - s.toNat / 2 ^ (62 - l.toNat) ∧
      (s.toNat + ct cnt i.toInt.toNat * step(l, size(l) - dist, tot).toNat) / 2 ^ (62 - l.toNat) ≤ 512 ∧
      1 ≤ (s.toNat + ct cnt i.toInt.toNat * step(l, size(l) - dist, tot).toNat) / 2 ^ (62 - l.toNat) - s.toNat / 2 ^ (62 - l.toNat) := by
  obtain ⟨c, q, -⟩ := H.at h h0 h2
  obtain ⟨t0, st, b, p, u, -⟩ := scale_of t E.1 n0
  have hp : pb nm i.toInt.toNat = -2 := by unfold pb; rw [hp]; rfl
  have most := R.1.most q hp
  have cell := Fair.cell (t := s.toNat) (R.2 _ q hp) t0 st b
  have z := t.size.2.2; have nn := t.nums
  have w := (mid_nat t).2.2
  generalize step(l, size(l) - dist, tot) = r at *
  have e : (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * r).toNat = s.toNat + ct cnt i.toInt.toNat * r.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, conv32_64, c, Nat.mod_eq_of_lt (a := ct cnt i.toInt.toNat * r.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
  have big := Nat.div_le_div_right (c := 2 ^ (62 - l.toNat)) most
  have low := Nat.div_le_div_right (c := 2 ^ (62 - l.toNat)) (Nat.le_add_right s.toNat (ct cnt i.toInt.toNat * r.toNat))
  rw [p] at big
  have sh : ∀ y : UInt64, y.toNat / 2 ^ (62 - l.toNat) ≤ 512 → part(l, y).toNat = y.toNat / 2 ^ (62 - l.toNat) := fun y hy => by
    rw [w, ite_eq_left (by omega), conv64_32, shr _ _ (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨e, ?_, by omega, cell⟩
  have s1 := sh (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * r) (by rw [e]; omega)
  have s2 := sh s (by omega)
  rw [e] at s1
  rw [sub32 (by rw [s1, s2]; exact low), s1, s2]
/-- So `weight < 1` never is. -/
theorem no_error {nm0 : Slice Int16} (t : Tally cnt len l N) (E : Ready cnt len l nm0 N dist tot) (n0 : ¬ tot = 0) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt)
    (H : Heads cnt len x) (R : RestAt cnt len l nm i dist tot mid(l) step(l, size(l) - dist, tot) s) (hp : nm.data[i.toInt.toNat]! = -2)
    (w : part(l, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(l, size(l) - dist, tot))) - part(l, s) < 1) : False := by
  obtain ⟨-, a, -, b⟩ := weight_of t E n0 h h0 h2 H R hp
  have w := UInt32.lt_iff_toNat_lt.1 w
  rw [a] at w; exact absurd b (Nat.not_le.2 w)
theorem rest_give {nm0 : Slice Int16} (t : Tally cnt len l N) (E : Ready cnt len l nm0 N dist tot) (n0 : ¬ tot = 0) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt)
    (H : Heads cnt len x) (R : RestAt cnt len l nm i dist tot mid(l) step(l, size(l) - dist, tot) s) (hp : nm.data[i.toInt.toNat]! = -2)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then (conv (part(l, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(l, size(l) - dist, tot))) - part(l, s)) : Int16) else nm.data[k]!) :
    RestAt cnt len l ns (i + 1) dist tot mid(l) step(l, size(l) - dist, tot) (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(l, size(l) - dist, tot)) := by
  obtain ⟨a1, a2, a3, a4⟩ := weight_of t E n0 h h0 h2 H R hp
  obtain ⟨-, q, n⟩ := H.at h h0 h2
  obtain ⟨g1, g2⟩ := put_other g
  have hp : pb nm i.toInt.toNat = -2 := by unfold pb; rw [hp]; rfl
  rw [conv32_16i (by rw [a2]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)), a2] at g2
  unfold RestAt
  rw [n, a1]
  refine ⟨R.1.give q hp g1 g2 a4, fun j hj e => ?_⟩
  by_cases o : j = i.toInt.toNat
  · subst o; rw [g2] at e; omega
  · rw [g1 j o] at e; exact R.2 j hj e
theorem rest_end {nm0 : Slice Int16} (t : Tally cnt len l N) (E : Ready cnt len l nm0 N dist tot) (n0 : ¬ tot = 0) (R : RestAt cnt len l nm i dist tot mid(l) step(l, size(l) - dist, tot) s)
    (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) : Done cnt len l nm := by
  have R := R.1
  rw [ended h3 h1 h2, H.1] at R
  exact R.done (scale_of t E.1 n0).2.2.2.1 (Nat.le_of_lt (E.1.nums t).2.1)
theorem conv_ne (h : ¬ tot = 0) : ¬ (conv tot : UInt64) = 0 := fun q => by
  have := conv32_64 tot; rw [q] at this; exact h (UInt32.toNat_inj.1 this.symm)

/-! ### If none waits, what is left goes round -/
theorem conv_len32 (len : UInt16) : (conv len : UInt32).toNat = len.toNat := by
  have := len.toNat_lt; show (UInt32.ofInt (len.toNat : Int)).toNat = _; simp [UInt32.ofInt]; omega
theorem round_start (t : Tally cnt len l N) (h : Ready cnt len l nm N dist 0) : RoundAt cnt len l nm 0 (size(l) - dist) := by
  obtain ⟨⟨a, b, c⟩, -⟩ := h
  have n := Waiting.nums t ⟨a, b, c⟩; have m := t.nums
  unfold RoundAt
  rw [n.2.2.2.1]
  exact ⟨Half.round (N := N) a b t.sum m.2.2.2.2.2.1 t.used, m.2.1⟩
theorem mod_nat {i' : UInt32} (t : Tally cnt len l N) (R : RoundAt cnt len l nm i' left) : ((i' + 1) % (conv len : UInt32)).toNat = (i'.toNat + 1) % len.toNat := by
  have := t.nums; have := R.2
  rw [UInt32.toNat_mod, conv_len32, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (a := i'.toNat + 1) (by omega)]
theorem len_ne (t : Tally cnt len l N) : ¬ (conv len : UInt32) = 0 := fun q => by
  have := conv_len32 len; rw [q] at this; change 0 = _ at this; have := t.nums; omega
variable {i' : UInt32}
theorem round_index (t : Tally cnt len l N) (R : RoundAt cnt len l nm i' left) (z : nm.data.size = 256) : 0 ≤ (conv i' : Int64).toInt ∧ (conv i' : Int64).toInt < (nm.data.size : Int) := by
  have := t.nums; have := R.2
  rw [conv32_i]; omega
theorem round_skip (t : Tally cnt len l N) (R : RoundAt cnt len l nm i' left) : RoundAt cnt len l nm ((i' + 1) % (conv len : UInt32)) left := by
  have e := mod_nat t R
  exact ⟨R.1, by rw [e]; exact Nat.mod_lt _ (by have := t.nums; omega)⟩
theorem round_up (t : Tally cnt len l N) (R : RoundAt cnt len l nm i' left) (z : nm.data.size = 256) (hl : 0 < left) (hp : 0 < nm.data[(conv i' : Int64).toInt.toNat]!)
    (g : ∀ k : Nat, ns.data[k]! = if k = (conv i' : Int64).toInt.toNat then nm.data[(conv i' : Int64).toInt.toNat]! + 1 else nm.data[k]!) : RoundAt cnt len l ns ((i' + 1) % (conv len : UInt32)) (left - 1) := by
  have e := mod_nat t R
  obtain ⟨g1, g2⟩ := put_other g
  have hl := UInt32.lt_iff_toNat_lt.1 hl; change 0 < _ at hl
  have hp := Int16.lt_iff_toInt_lt.1 hp; change 0 < _ at hp
  obtain ⟨R, y⟩ := R
  rw [conv32_i, Int.toNat_natCast] at g1 g2 hp
  have small : pb nm i'.toNat ≤ 512 := by
    have a : cells (pb nm i'.toNat) ≤ _ := upto_single (f := fun j => cells (pb nm j)) y
    have c : cells (pb nm i'.toNat) = (pb nm i'.toNat).toNat := Zstd.Written.cells_other (by unfold pb; omega)
    have := R.sum; have := t.size; omega
  have o : (1 : Int16).toInt = 1 := rfl
  rw [add16 (by unfold pb at small; omega) (by unfold pb at small; omega), o] at g2
  refine ⟨?_, by rw [e]; exact Nat.mod_lt _ (by have := t.nums; omega)⟩
  rw [sub32 (by show 1 ≤ _; omega)]
  exact R.up y hp g1 g2 hl
theorem round_end (R : RoundAt cnt len l nm i' left) (h : ¬ 0 < left) : Done cnt len l nm := by
  have h : left.toNat = 0 := Nat.eq_zero_of_not_pos fun q => h (UInt32.lt_iff_toNat_lt.2 (by show 0 < _; exact q))
  have R := R.1; rw [h] at R; exact R.done
theorem gap_le (q : Nat → Int) (n i : Nat) : gap q n i ≤ n := by unfold gap; have := List.findIdx_le_length (p := fun k => decide (0 < q ((i + k) % n))) (xs := List.range n); simpa using this
/-- The next symbol is nearer to one that gets a cell. -/
theorem gap_next {q : Nat → Int} {n i : Nat} (hi : i < n) (h : ∃ j, j < n ∧ 0 < q j) (h0 : ¬ 0 < q i) : gap q n ((i + 1) % n) < gap q n i := by
  obtain ⟨j, hj, hq⟩ := h
  have ex : ∃ k ∈ List.range n, decide (0 < q ((i + k) % n)) = true := by
    refine ⟨(j + n - i) % n, List.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.add_mod_mod, show i + (j + n - i) = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]; exact decide_eq_true hq
  have lt := List.findIdx_lt_length_of_exists ex
  have at' := List.findIdx_getElem (w := lt)
  rw [List.length_range] at lt
  simp only [List.getElem_range, decide_eq_true_eq] at at'
  change gap q n i < n at lt
  change 0 < q ((i + gap q n i) % n) at at'
  generalize hk : gap q n i = k at *
  obtain _ | k := k
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hi] at at'; exact absurd at' h0
  · refine Nat.lt_succ_of_le (Nat.le_of_not_lt fun c => ?_)
    have := List.not_of_lt_findIdx (p := fun m => decide (0 < q (((i + 1) % n + m) % n))) (xs := List.range n) (i := k) c
    simp only [List.getElem_range, decide_eq_false_iff_not] at this
    rw [Nat.mod_add_mod, show i + 1 + k = i + (k + 1) by omega] at this
    exact this at'
theorem turns_skip (t : Tally cnt len l N) (R : RoundAt cnt len l nm i' left) (hp : ¬ 0 < nm.data[(conv i' : Int64).toInt.toNat]!) : (turns len nm ((i' + 1) % (conv len : UInt32)) left).toNat < (turns len nm i' left).toNat := by
  rw [conv32_i, Int.toNat_natCast] at hp
  have := gap_next (q := pb nm) R.2 R.1.one fun q => hp (Int16.lt_iff_toInt_lt.2 q)
  unfold turns
  rw [mod_nat t R, Int.toNat_natCast, Int.toNat_natCast]; omega
theorem turns_up (hl : 0 < left) : (turns len ns ((i' + 1) % (conv len : UInt32)) (left - 1)).toNat < (turns len nm i' left).toNat := by
  have hl := UInt32.lt_iff_toNat_lt.1 hl; change 0 < _ at hl
  have := gap_le (pb ns) len.toNat ((i' + 1) % (conv len : UInt32)).toNat
  unfold turns
  rw [Int.toNat_natCast, Int.toNat_natCast, sub32 (by show 1 ≤ _; omega), show (1 : UInt32).toNat = 1 from rfl]
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ left.toNat from hl)
  rw [e, Nat.add_sub_cancel_left, Nat.add_mul, Nat.one_mul]; omega

/-! ### `normalizeCount`: each its share, rounded -/
theorem least_nat (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) : least(l, a).toNat = N / 2 ^ l.toNat := by
  have n := t.nums
  have q : (a >>> Int64.ofNat l.toNat).toInt = ((N / 2 ^ l.toNat : Nat) : Int) := by
    rw [shr64i _ (by rcases t.log with rfl | rfl | rfl | rfl | rfl <;> decide), ha]; simp
  have le := Nat.div_le_self N (2 ^ l.toNat)
  generalize N / 2 ^ l.toNat = y at *
  rw [ite_eq_left (by omega), conv_count (by omega) (by omega), q]; rfl
theorem remain_ne (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) : ¬ (conv a : UInt64) = 0 := fun q => by
  have := (remain_nat t ha).2
  rw [q] at this; change 0 = _ at this; have := t.nums; omega
/-- A share is a cell at least, and no more than all. -/
theorem share_nums {c : UInt32} (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) (h : ¬ c ≤ least(l, a)) (hc : c.toNat ≤ N) : 1 ≤ share(l, a, c).toInt ∧ share(l, a, c).toInt ≤ 512 := by
  have n := t.nums
  have h : N / 2 ^ l.toNat < c.toNat := by rw [← least_nat t ha]; exact Nat.lt_of_not_le fun q => h (UInt32.le_iff_toNat_le.2 q)
  obtain ⟨s1, s2, s3⟩ := Zstd.Written.share n.2.2.2.2.2.1 n.2.2.2.2.2.2 ⟨n.2.2.2.1, n.2.2.2.2.1⟩ h hc
  have w := (mid_nat t).2.2
  have m : ((conv c : UInt64) * ((4611686018427387904 : UInt64) / (conv a : UInt64))).toNat = c.toNat * (2 ^ 62 / N) := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, conv32_64, (remain_nat t ha).2, show (4611686018427387904 : UInt64).toNat = 2 ^ 62 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt s1 (by decide))
  have z := t.size.2.2
  have v : (((conv c : UInt64) * ((4611686018427387904 : UInt64) / (conv a : UInt64))) >>> UInt64.ofNat (62 - l.toNat)).toNat = c.toNat * (2 ^ 62 / N) / 2 ^ (62 - l.toNat) := by rw [shr _ _ (by omega), m]
  rw [w, ite_eq_left (by omega), conv64_16i (by omega), v]
  omega
theorem first_start (t : Tally cnt len l N) : FirstAt cnt l nm N 0 (if l.toNat < 16 then (1 : Int16) <<< Int16.ofNat l.toNat else 0) 0 0 := by
  refine ⟨?_, by decide⟩
  have e : (if l.toNat < 16 then (1 : Int16) <<< Int16.ofNat l.toNat else 0).toInt = ((2 ^ l.toNat : Nat) : Int) := by
    rcases t.log with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [e]; exact First.start
/-- The numbers of `First` stay small. -/
theorem first_nums (t : Tally cnt len l N) (r : FirstAt cnt l nm N i st big lp) (h : i.toInt.toNat ≤ len.toNat) : -28000 ≤ st.toInt ∧ st.toInt ≤ 512 ∧ 0 ≤ lp.toInt ∧ lp.toInt ≤ 513 := by
  have n := t.nums; have z := t.size
  have a := First.near r.1
  have b := First.pos r.1
  omega
theorem first_none (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (r : FirstAt cnt l nm N i st big lp)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 0 else nm.data[k]!) (z : x.data[i.toInt.toNat]! = 0) : FirstAt cnt l ns N (i + 1) st big lp := by
  obtain ⟨c, q, nx⟩ := H.at h h0 h2
  obtain ⟨g1, g2⟩ := put_other g
  unfold FirstAt
  rw [nx]; exact ⟨r.1.none g1 g2 (by rw [← c, z]; rfl), r.2⟩
theorem first_low (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (r : FirstAt cnt l nm N i st big lp)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then -1 else nm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (o : x.data[i.toInt.toNat]! ≤ least(l, a)) : FirstAt cnt l ns N (i + 1) (st - 1) big lp := by
  obtain ⟨c, q, nx⟩ := H.at h h0 h2
  obtain ⟨g1, g2⟩ := put_other g
  have n := first_nums t r (by omega)
  have o := UInt32.le_iff_toNat_le.1 o
  rw [least_nat t ha, c] at o
  have one : (1 : Int16).toInt = 1 := rfl
  unfold FirstAt
  rw [nx, sub16 (by omega) (by omega)]
  exact ⟨r.1.low g1 g2 (fun q => z (UInt32.toNat_inj.1 (c.trans q))) o, r.2⟩
theorem first_high (t : Tally cnt len l N) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (r : FirstAt cnt l nm N i st big lp)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then p else nm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (hp : 1 ≤ p.toInt ∧ p.toInt ≤ 513) :
    (lp < p → FirstAt cnt l ns N (i + 1) (st - p) i p) ∧ (¬ lp < p → FirstAt cnt l ns N (i + 1) (st - p) big lp) := by
  obtain ⟨c, q, nx⟩ := H.at h h0 h2
  obtain ⟨g1, g2⟩ := put_other g
  have n := first_nums t r (by omega)
  have s : (st - p).toInt = st.toInt - p.toInt := sub16 (by omega) (by omega)
  have q : ct cnt i.toInt.toNat ≠ 0 := fun q => z (UInt32.toNat_inj.1 (c.trans q))
  unfold FirstAt
  rw [nx, s]
  exact ⟨fun w => ⟨r.1.high g1 g2 q hp.1 hp.2 (Or.inr ⟨rfl, rfl⟩), h0⟩, fun w => ⟨r.1.high g1 g2 q hp.1 hp.2 (Or.inl ⟨rfl, rfl, mt Int16.lt_iff_toInt_lt.2 w⟩), r.2⟩⟩
theorem share_up {q : Int16} (h : 1 ≤ q.toInt ∧ q.toInt ≤ 512) : (1 ≤ q.toInt ∧ q.toInt ≤ 513) ∧ 1 ≤ (q + 1).toInt ∧ (q + 1).toInt ≤ 513 := by
  have o : (1 : Int16).toInt = 1 := rfl
  rw [add16 (by omega) (by omega)]; omega
/-- The share of the symbol that the loop is at. -/
theorem share_in (t : Tally cnt len l N) (ha : a.toInt = (N : Int)) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x) (c : ¬ x.data[i.toInt.toNat]! ≤ least(l, a)) :
    1 ≤ share(l, a, x.data[i.toInt.toNat]!).toInt ∧ share(l, a, x.data[i.toInt.toNat]!).toInt ≤ 512 := by
  obtain ⟨e, q, -⟩ := H.at h h0 h2
  exact share_nums t ha c (by rw [e]; exact (t.le q).1)
/-- As an index of `rtbTable`. -/
theorem share_index {q : Int16} (h : 1 ≤ q.toInt ∧ q.toInt ≤ 512) (l : q < 8) : 0 ≤ (conv q : Int64).toInt ∧ (conv q : Int64).toInt < 8 := by
  have l := Int16.lt_iff_toInt_lt.1 l
  change _ < (8 : Int) at l
  rw [conv16i_i]; omega
/-- The symbol with the most. -/
theorem first_most (t : Tally cnt len l N) (r : FirstAt cnt l nm N i st big lp) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x)
    (z : nm.data.size = 256) :
    0 ≤ big.toInt ∧ big.toInt < (nm.data.size : Int) ∧ 0 < lp.toInt ∧ pb nm big.toInt.toNat = lp.toInt := by
  have n := t.nums
  obtain ⟨r1, r2⟩ := r
  rw [ended h3 h1 h2, H.1] at r1
  obtain ⟨a, b, c⟩ := r1.some t.sum n.2.2.2.2.2.1 t.used
  exact ⟨r2, by omega, a, c⟩
theorem first_end (t : Tally cnt len l N) (r : FirstAt cnt l nm N i st big lp) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (H : Heads cnt len x)
    (z : nm.data.size = 256) (q : ¬ nm.data[big.toInt.toNat]! >>> 1 ≤ -st) (g : ∀ k : Nat, ns.data[k]! = if k = big.toInt.toNat then nm.data[big.toInt.toNat]! + st else nm.data[k]!) : Done cnt len l ns := by
  obtain ⟨-, -, m1, m2⟩ := first_most t r h3 h1 h2 H z
  have k := first_nums t r (by rw [ended h3 h1 h2, H.1]; exact Nat.le_refl _)
  obtain ⟨g1, g2⟩ := put_other g
  have r1 := r.1
  rw [ended h3 h1 h2, H.1] at r1
  have ng : (-st).toInt = -st.toInt := by rw [Int16.toInt_neg, Int.bmod_eq_of_le] <;> omega
  have q := Int.lt_of_not_ge fun x => q (Int16.le_iff_toInt_le.2 x)
  unfold pb at m2 g2
  rw [half16, m2, ng] at q
  exact r1.done t.sum t.nums.2.2.2.2.2.1 t.used q g1 (by unfold pb; rw [g2, add16 (by omega) (by omega), m2])
/-! ### For the conditions that `vcgen` makes of the two functions -/
open Lean Elab Tactic Meta in
/-- Name the values behind the pointers that the context says are not nil. -/
elab "z_some" : tactic => do
  for _ in [0:20] do
    let done ← withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some e := (← instantiateMVars d.type).not? | continue
        let some (_, a, b) := e.eq? | continue
        if a.isFVar && b.isAppOf ``Option.none then
          liftMetaTactic fun g => do
            let #[n, s] ← g.cases a.fvarId! | throwError "z_some: not an option"
            -- `contradiction` looks at all hypotheses, and gives up at a number such as 2^32 - 1.
            n.mvarId.withContext do n.mvarId.assign (← mkFalseElim (← n.mvarId.getType) (mkApp (n.subst.get d.fvarId) (← mkEqRefl (n.subst.apply b))))
            return [s.mvarId]
          return true
      return false
    unless done do return
theorem size_of {d ns : Slice Int16} (z : d.data.size = 256) (h : ns.data.size = d.data.size) : ns.data.size = 256 := h.trans z
theorem int_of {n : Int64} (h : 0 ≤ n.toInt) : n.toInt = ((n.toInt.toNat : Nat) : Int) := (Int.toNat_of_nonneg h).symm
/-- The lemmas about the loops of `normalizeCount2`, each for the conditions of its form. -/
macro "s_loops" : tactic => `(tactic| first
  | with_reducible exact Bridge.Sharing.at_norm a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.rare_start a! a!
  | with_reducible exact Bridge.Sharing.rare_none a! a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.rare_low a! a! a! a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.rare_one a! a! a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.rare_wait a! a! a! a! a! a! a! a! a!
  | with_reducible exact (Bridge.Sharing.left_ne a! a!).1
  | with_reducible exact (Bridge.Sharing.left_ne a! a!).2.1
  | with_reducible exact (Bridge.Sharing.left_ne a! (Bridge.Sharing.wait_of a! a! a! a! a! a!).1).1
  | with_reducible exact (Bridge.Sharing.left_ne a! (Bridge.Sharing.wait_of a! a! a! a! a! a!).1).2.1
  | with_reducible exact Bridge.Sharing.second_start a! a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.second_skip a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.second_take a! a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.rest_start a! a! a!
  | with_reducible exact Bridge.Sharing.rest_skip a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.rest_give a! a! a! a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.rest_end a! a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.conv_ne a!
  | with_reducible exact Bridge.Sharing.round_start a! a!
  | with_reducible exact Bridge.Sharing.round_skip a! a!
  | with_reducible exact Bridge.Sharing.round_up a! a! (Bridge.Sharing.size_of a! a!) a! a! a!
  | with_reducible exact (Bridge.Sharing.round_index a! a! (Bridge.Sharing.size_of a! a!)).1
  | with_reducible exact (Bridge.Sharing.round_index a! a! (Bridge.Sharing.size_of a! a!)).2
  | with_reducible exact Bridge.Sharing.round_end a! a!
  | with_reducible exact Bridge.Sharing.len_ne a!
  | with_reducible exact Bridge.Sharing.turns_skip a! a! a!
  | with_reducible exact Bridge.Sharing.turns_up a!)
/-- What is known behind the first two loops, and that the third is never reached. -/
macro "s_facts" : tactic => `(tactic| (
  (try first | have E := Bridge.Sharing.ready_of a! a! a! a! a! a! a! | have E := Bridge.Sharing.ready_second a! a! a! a! a!)
  (try exact (Bridge.Sharing.poor a! a!).elim)
  (try exact (Bridge.Sharing.no_error a! a! a! a! a! a! a! a! a! a!).elim)))
/-- The share of the symbol that the loop of `normalizeCount` is at. -/
macro "s_share" : tactic => `(tactic| have S := Bridge.Sharing.share_in a! a! a! a! a! a! a!)
/-- The lemmas about the loop of `normalizeCount`. -/
macro "s_first" : tactic => `(tactic| first
  | with_reducible exact Bridge.Sharing.remain_ne a! a!
  | with_reducible exact Bridge.Sharing.at_norm a! a! a! a! a! (Bridge.Sharing.size_of a! a!)
  | with_reducible exact Bridge.Sharing.first_start a!
  | with_reducible exact Bridge.Sharing.first_none a! a! a! a! a! a! a!
  | with_reducible exact Bridge.Sharing.first_low a! a! a! a! a! a! a! a! a! a!
  | with_reducible exact (Bridge.Sharing.first_high a! a! a! a! a! a! a! a! (Bridge.Sharing.share_up a!).1).1 a!
  | with_reducible exact (Bridge.Sharing.first_high a! a! a! a! a! a! a! a! (Bridge.Sharing.share_up a!).1).2 a!
  | with_reducible exact (Bridge.Sharing.first_high a! a! a! a! a! a! a! a! (Bridge.Sharing.share_up a!).2).1 a!
  | with_reducible exact (Bridge.Sharing.first_high a! a! a! a! a! a! a! a! (Bridge.Sharing.share_up a!).2).2 a!
  | with_reducible exact (Bridge.Sharing.share_index a! a!).1
  | with_reducible exact (Bridge.Sharing.first_most a! a! a! a! a! a! (Bridge.Sharing.size_of a! a!)).1
  | with_reducible exact (Bridge.Sharing.first_most a! a! a! a! a! a! (Bridge.Sharing.size_of a! a!)).2.1
  | with_reducible exact Bridge.Sharing.first_end a! a! a! a! a! a! (Bridge.Sharing.size_of a! a!) a! a!
  | with_reducible exact (Bridge.Sharing.first_most a! a! a! a! a! a! a!).1
  | with_reducible exact (Bridge.Sharing.first_most a! a! a! a! a! a! a!).2.1
  | with_reducible exact Bridge.Sharing.first_end a! a! a! a! a! a! a! a! a!)
end Bridge.Sharing
