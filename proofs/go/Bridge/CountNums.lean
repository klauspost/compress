import Bridge.CountRoom
import Bridge.NumInt
import TCB.Counts
/-! `writeCount` of zstd: the steps of `WrittenCount.lean` and `CountRoom.lean` in Go's numbers, about the arrays themselves. `nm` has the probabilities, `len` is `symbolLen`, and `l` the log of
the table. The table goes behind the bytes of `old`, and `o` counts all bytes of the output. -/
open Go2Lean Zstd.Written Zstd.Fse
namespace Bridge.Writing
/-- The first `i` probabilities are written, `n` bits wait in `c`, and what is left to give out is `most`, less 1. With `prev`, it still has to be said how many zeros follow, and with `paid`
that is just done. -/
structure At (nm : Slice Int16) (len : UInt16) (l : UInt8) (old : Slice UInt8) (i : UInt16) (most : Int16) (prev paid : Bool) (c : UInt32) (n : UInt64) (out : Slice UInt8) (o : Int64) : Prop where
  said : Counting l.toNat (pl nm len) i.toNat most.toInt.toNat prev ⟨c.toNat, n.toNat, ((nb out).take o.toInt.toNat).drop old.data.size⟩
  room : Room l.toNat i.toNat (8 * (o.toInt.toNat - old.data.size) + n.toNat) most.toInt.toNat prev paid
  pos : (old.data.size : Int) ≤ o.toInt ∧ o.toInt ≤ out.data.size
  one : 1 ≤ most.toInt
  keep : (nb out).take old.data.size = nb old
  size : out.data.size = old.data.size + (len.toNat * l.toNat / 8 + 5)
/-- `t` is a power of two, and `m` its logarithm plus 1. -/
def Power (t : Int16) (m : UInt64) : Prop := ∃ k, k ≤ 9 ∧ t.toInt = ((2 ^ k : Nat) : Int) ∧ m.toNat = k + 1
/-- The probabilities from `i` up to `j` are 0. -/
def Zeros (nm : Slice Int16) (len i j : UInt16) : Prop := i.toNat ≤ j.toNat ∧ j.toNat ≤ len.toNat ∧ ∀ k, i.toNat ≤ k → k < j.toNat → (pl nm len).getD k 0 = 0
/-- The bits for the zeros from `i` up to `j`, fewer than 24, still fit in 32 bits. -/
def Waits (i j : UInt16) (n : UInt64) : Prop := 1 ≤ n.toNat ∧ n.toNat + 2 * ((j.toNat - i.toNat) / 3) ≤ 30 ∧ j.toNat < i.toNat + 24
/-- Before each number, all zeros are written. If their bits are just paid, the number is not 0. -/
def Mid (nm : Slice Int16) (len : UInt16) (l : UInt8) (old : Slice UInt8) (i : UInt16) (most : Int16) (c : UInt32) (n : UInt64) (out : Slice UInt8) (o : Int64) : Prop :=
  1 ≤ n.toNat ∧ n.toNat ≤ 16 ∧ ∃ b, At nm len l old i most false b c n out o ∧ (b = false ∨ (pl nm len).getD i.toNat 0 ≠ 0)

variable {nm : Slice Int16} {len i j : UInt16} {l : UInt8} {old out out1 out2 : Slice UInt8} {most t r : Int16} {prev paid : Bool} {c x : UInt32} {n m : UInt64} {o : Int64}

/-! ### Bytes and bits -/
theorem get_list {k : Nat} {a : Slice UInt8} (h : k < a.data.size) : (nb a)[k]'(by simpa using h) = (a.data[k]!).toNat := by simp [h]
/-- Go writes 16 bits as two bytes. -/
theorem put_two {o : Nat} (h1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = o then conv c else out.data[k]!)
    (h2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = o + 1 then conv (c >>> 8) else out1.data[k]!) (room : o + 2 ≤ out.data.size) :
    (nb out2).take (o + 2) = (nb out).take o ++ bytes c.toNat 2 := by
  refine List.ext_getElem (by simp [bytes_length]; omega) fun k a b => ?_
  have hk : k < o + 2 := by simp at a; omega
  rw [List.getElem_take, get_list (by omega), g2 k]
  by_cases q : k < o
  · rw [ite_eq_right (by omega), g1 k, ite_eq_right (by omega), List.getElem_append_left (by simp; omega), List.getElem_take, get_list (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    have l : ((nb out).take o).length = o := by simp; omega
    simp only [l]
    obtain rfl | rfl : k = o ∨ k = o + 1 := by omega
    · rw [ite_eq_right (by omega), g1 _, ite_eq_left rfl]; simp [bytes, conv32_8]
    · rw [ite_eq_left rfl, conv32_8, shr32]; simp [bytes, show o + 1 - o = 1 by omega]
/-- `x` in `m` bits more. -/
theorem added_of {n m : Nat} (h : c.toNat < 2 ^ n) (hx : x.toNat < 2 ^ m) (l : n + m ≤ 32) (h0 : n < 32) {bs : List Nat} :
    (⟨c.toNat, n, bs⟩ : Bits).Added ⟨(c + if n < 32 then x <<< UInt32.ofNat n else 0).toNat, n + m, bs⟩ x.toNat m := by
  have p : x.toNat * 2 ^ n + c.toNat < 2 ^ 32 := by
    have := put_lt (v := x.toNat) (n := m) h
    unfold put at this; rw [Nat.mod_eq_of_lt hx] at this
    have := Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (show 0 < 2 by decide) l)
    omega
  refine ⟨rfl, rfl, ?_⟩
  show (c + _).toNat = put c.toNat n x.toNat m
  unfold put
  rw [ite_eq_left h0, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.mod_eq_of_lt h0, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show x.toNat * 2 ^ n < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
/-- 24 zeros at once. -/
theorem counting_far {L i most : Nat} {c : List Int} {w w' : Bits} (h : Counting L c i most true w) (a : w.Added w' 65535 16) (hi : i + 24 ≤ c.length) (z : ∀ k, i ≤ k → k < i + 24 → c.getD k 0 = 0) :
    Counting L c (i + 24) most true w' := by
  obtain ⟨k, p, e⟩ := a.all h.ok
  obtain ⟨t, f⟩ := take_zeros (by omega) hi z
  obtain ⟨bs, b1, b2⟩ := h.said
  refine ⟨k, ⟨bs ++ (List.replicate 8 [true, true]).flatten, ?_, ?_⟩, by rw [f]; exact h.left, hi, h.more⟩
  · rw [p, e, low_put h.ok.lt, b1, List.append_assoc, show Zstd.Input.low 65535 16 = (List.replicate 8 [true, true]).flatten by decide]
  · have := b2.three 8
    rw [t, show i + 24 - i = 3 * 8 by omega]; simpa using this

/-! ### Go's numbers -/
theorem Table.nums (h : Table nm len l) : 5 ≤ l.toNat ∧ l.toNat ≤ 9 ∧ (pl nm len).length = len.toNat ∧ 32 ≤ 2 ^ l.toNat ∧ 2 ^ l.toNat ≤ 512 := by
  obtain ⟨a, b, c, d, -⟩ := h
  have e := d.log
  exact ⟨e.1, e.2, by simp; omega, Nat.pow_le_pow_right (show 0 < 2 by decide) e.1, Nat.pow_le_pow_right (show 0 < 2 by decide) e.2⟩
theorem lt16 {a b : Int16} : a < b ↔ a.toInt < b.toInt := Int16.lt_iff_toInt_lt
theorem u16_32 (x : UInt16) : (conv x : UInt32).toNat = x.toNat := by have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
theorem i64_16 {x : Int64} (h0 : -32768 ≤ x.toInt) (h : x.toInt < 32768) : (conv x : Int16).toInt = x.toInt := by
  show (Int16.ofInt x.toInt).toInt = _; rw [Int16.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int16.size] <;> omega
theorem twice {t : Int16} (h0 : 0 ≤ t.toInt) (h : t.toInt < 16384) : (2 * t).toInt = 2 * t.toInt := by
  rw [Int16.toInt_mul, show (2 : Int16).toInt = 2 from rfl, Int.bmod_eq_of_le] <;> omega
theorem next (h : i.toNat ≤ 300) : (i + 1).toNat = i.toNat + 1 := by rw [UInt16.toNat_add]; show (_ + 1) % 65536 = _; omega
theorem two_more (h : n.toNat ≤ 1000) : (n + 2).toNat = n.toNat + 2 := by rw [UInt64.toNat_add]; show (_ + 2) % 2 ^ 64 = _; omega
/-- `1 << tableLog`, and with one more, as numbers of 16 bits. -/
theorem Table.tops (h : Table nm len l) : (conv ((if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) + 1) : Int16).toInt = ((2 ^ l.toNat + 1 : Nat) : Int) ∧
    (conv (if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) : Int16).toInt = ((2 ^ l.toNat : Nat) : Int) := by
  obtain ⟨-, l9, -, b0, b⟩ := h.nums
  have e := shift_int (x := l) (by omega)
  generalize (if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) = y at *
  have y1 : (y + 1).toInt = y.toInt + 1 := next_int (by omega) (by omega)
  exact ⟨by rw [i64_16 (by omega) (by omega)]; omega, by rw [i64_16 (by omega) (by omega)]; omega⟩
/-- `maxHeaderSize`. -/
theorem Table.head (h : Table nm len l) : (((conv len : Int64) * conv l) >>> 3 + 3 + 2).toInt = ((len.toNat * l.toNat / 8 + 5 : Nat) : Int) := by
  obtain ⟨-, l9, -⟩ := h.nums
  have h3 := h.2.2.1
  have a := conv16_i len
  have b := conv8_i l
  generalize (conv len : Int64) = x at *
  generalize (conv l : Int64) = y at *
  generalize len.toNat = m at *
  generalize l.toNat = l at *
  have x' : x = Int64.ofNat m := Int64.toInt_inj.1 (by rw [a, Int64.toInt_ofNat_of_lt (by omega)])
  have y' : y = Int64.ofNat l := Int64.toInt_inj.1 (by rw [b, Int64.toInt_ofNat_of_lt (by omega)])
  subst x' y'
  have k : ∀ m : Fin 54, ∀ l : Fin 10, ((Int64.ofNat m.val * Int64.ofNat l.val) >>> 3 + 3 + 2).toInt = ((m.val * l.val / 8 + 5 : Nat) : Int) := by decide +kernel
  exact k ⟨m, by omega⟩ ⟨l, by omega⟩
theorem Table.head_le (h : Table nm len l) : len.toNat * l.toNat / 8 + 5 ≤ 100 := by
  have := h.nums; have := h.2.2.1
  have := Nat.mul_le_mul (show len.toNat ≤ 53 by omega) (show l.toNat ≤ 9 by omega)
  omega

/-! ### The steps -/
theorem At.start (h : Table nm len l) (hs : (out.data.size : Int) = old.data.size + (((conv len : Int64) * conv l) >>> 3 + 3 + 2).toInt) (hk : out.data.toList.take old.data.size = old.data.toList) :
    At nm len l old 0 (conv ((if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) + 1)) false false (conv (l - 5)) 4 out old.len := by
  have t := h.tops.1
  have n := h.nums
  rw [h.head] at hs
  have oi := len_int old
  have e : (conv (l - 5) : UInt32).toNat = l.toNat - 5 := by rw [conv8_32]; exact sub8 (k := 5) (by decide) (by omega)
  have on : old.len.toInt.toNat = old.data.size := by omega
  refine ⟨?_, ?_, by omega, by omega, ?_, by omega⟩
  · rw [t, Int.toNat_natCast, on]
    refine Counting.start ⟨n.1, n.2.1⟩ ?_
    rw [e, List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]; rfl
  · rw [t, Int.toNat_natCast, on, Nat.sub_self]; exact Room.start
  · rw [← List.map_take, hk]
theorem Power.start (h : Table nm len l) : Power (conv (if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0)) (conv (l + 1)) := by
  have n := h.nums
  refine ⟨_, n.2.1, h.tops.2, ?_⟩
  rw [conv8_64, UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
theorem Table.tops_le (h : Table nm len l) : (conv (if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) : Int16).toInt ≤ (conv ((if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) + 1) : Int16).toInt ∧
    (conv ((if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) + 1) : Int16).toInt < 2 * (conv (if l.toNat < 64 then (1 : Int64) <<< Int64.ofNat l.toNat else 0) : Int16).toInt := by
  obtain ⟨a, b⟩ := h.tops
  have := h.nums; rw [a, b]; omega
/-- There is room for two bytes where Go writes them. -/
theorem At.two (h : At nm len l old i most prev paid c n out o) (T : Table nm len l) (h16 : 16 < n) : o.toInt.toNat + 2 ≤ out.data.size := by
  have h16 : 16 < n.toNat := UInt64.lt_iff_toNat_lt.1 h16
  have := T.nums; have := h.said.le; have := h.one; have := h.pos; have s := h.size
  have := h.room.two (n := len.toNat) ⟨by omega, by omega⟩ (by omega) (by omega) h16
  omega
/-- 16 bits go to the output. -/
theorem At.flush (h : At nm len l old i most prev paid c n out o) (h1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = o.toInt.toNat then conv c else out.data[k]!)
    (h2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = (o + 1).toInt.toNat then conv (c >>> 8) else out1.data[k]!) (T : Table nm len l) (h16 : 16 < n) :
    At nm len l old i most prev paid (c >>> 16) (n - 16) out2 (o + 2) ∧ (n - 16).toNat = n.toNat - 16 := by
  have room := h.two T h16
  have h16 : 16 < n.toNat := UInt64.lt_iff_toNat_lt.1 h16
  have z := out.size_lt
  obtain ⟨p1, p2⟩ := h.pos
  have o1 : (o + 1).toInt = o.toInt + 1 := by rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  have o2 : (o + 2).toInt = o.toInt + 2 := by rw [Int64.toInt_add, show (2 : Int64).toInt = 2 from rfl, Int.bmod_eq_of_le] <;> omega
  have n2 : (n - 16).toNat = n.toNat - 16 := sub64 (k := 16) (by decide) (by omega)
  have two := put_two h1 g1 h2 (by rw [show (o + 1).toInt.toNat = o.toInt.toNat + 1 by omega] at g2; exact g2) room
  have o2' : (o + 2).toInt.toNat = o.toInt.toNat + 2 := by omega
  refine ⟨⟨h.said.moved (Bits.moved_of (k := 2) (by show 16 ≤ n.toNat; omega) ?_ n2 ?_), ?_, by omega, h.one, ?_, by rw [h2, h1]; exact h.size⟩, n2⟩
  · show ((nb out2).take (o + 2).toInt.toNat).drop _ = _
    rw [o2', two, List.drop_append_of_le_length (by rw [List.length_take, nb_len]; omega)]
  · show (c >>> 16).toNat = c.toNat / 2 ^ 16; rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  · rw [o2', n2, show 8 * (o.toInt.toNat + 2 - old.data.size) + (n.toNat - 16) = 8 * (o.toInt.toNat - old.data.size) + n.toNat by omega]; exact h.room
  · have a := congrArg (List.take old.data.size) two
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_append_of_le_length (by rw [List.length_take, nb_len]; omega), List.take_take, Nat.min_eq_left (by omega)] at a
    rw [a]; exact h.keep

/-- Where the two bytes go. -/
theorem At.places (R : o.toInt.toNat + 2 ≤ out.data.size) (h : At nm len l old i most prev paid c n out o) : 0 ≤ o.toInt ∧ o.toInt < out.data.size ∧ (o + 1).toInt = o.toInt + 1 ∧ (o + 2).toInt = o.toInt + 2 := by
  have := out.size_lt; have := h.pos
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  · rw [Int64.toInt_add, show (2 : Int64).toInt = 2 from rfl, Int.bmod_eq_of_le] <;> omega
theorem Zeros.none (h : At nm len l old i most prev paid c n out o) (T : Table nm len l) : Zeros nm len i i := by
  have := h.said.le; rw [T.nums.2.2.1] at this
  exact ⟨Nat.le_refl _, this, fun k a b => absurd b (by omega)⟩
/-- The next code that is not 0 comes before the end. -/
theorem Zeros.lt (z : Zeros nm len i j) (h : At nm len l old i most prev paid c n out o) (h1 : 1 < most) (T : Table nm len l) : j.toNat < len.toNat := by
  have q := T.nums.2.2.1
  rw [← q]
  have : 1 < most.toInt := lt16.1 h1
  exact h.said.zeros (by omega) T.2.2.2.1 z.1 (by have := z.2.1; omega) z.2.2
theorem norm_at (T : Table nm len l) (h : i.toNat < len.toNat) : (pl nm len).getD i.toNat 0 = (nm.data[(conv i : Int64).toInt.toNat]!).toInt := by
  have s := T.1; have := T.2.2.1
  rw [at_u16]
  simp [List.getD_eq_getElem?_getD, h, show i.toNat < nm.data.size by omega]
theorem index_at (T : Table nm len l) (h : i.toNat < len.toNat) : 0 ≤ (conv i : Int64).toInt ∧ (conv i : Int64).toInt < nm.data.size := by
  have s := T.1; have := T.2.2.1; rw [conv16_i, s]; omega
theorem Zeros.index (z : Zeros nm len i j) (h : At nm len l old i most prev paid c n out o) (h1 : 1 < most) (T : Table nm len l) : 0 ≤ (conv j : Int64).toInt ∧ (conv j : Int64).toInt < nm.data.size := index_at T (z.lt h h1 T)
theorem Zeros.next (z : Zeros nm len i j) (h : At nm len l old i most prev paid c n out o) (h1 : 1 < most) (T : Table nm len l) (e : nm.data[(conv j : Int64).toInt.toNat]! = 0) : Zeros nm len i (j + 1) := by
  have q := z.lt h h1 T
  have w := T.2.2.1
  obtain ⟨a, b, f⟩ := z
  refine ⟨by rw [Writing.next (by omega)]; omega, by rw [Writing.next (by omega)]; omega, fun k x y => ?_⟩
  rw [Writing.next (by omega)] at y
  by_cases q' : k = j.toNat
  · rw [q']; exact (norm_at T q).trans (by rw [e]; rfl)
  · exact f k x (by omega)
theorem Zeros.less (z : Zeros nm len i j) (h : At nm len l old i most prev paid c n out o) (h1 : 1 < most) (T : Table nm len l) : (300 - ((j + 1).toNat : Int)).toNat < (300 - (j.toNat : Int)).toNat := by
  have := z.lt h h1 T; have := T.2.2.1; rw [Writing.next (by omega)]; omega
theorem Zeros.on (z : Zeros nm len i j) (T : Table nm len l) {k : UInt16} (hk : k.toNat ≤ 24) (h : i + k ≤ j) : (i + k).toNat = i.toNat + k.toNat ∧ i.toNat + k.toNat ≤ j.toNat ∧ j.toNat ≤ 53 := by
  have := z.2.1; have := z.1; have := T.2.2.1
  have := UInt16.le_iff_toNat_le.1 h
  have e : (i + k).toNat = (i.toNat + k.toNat) % 65536 := UInt16.toNat_add ..
  omega
theorem Zeros.off (z : Zeros nm len i j) (T : Table nm len l) {k : UInt16} (hk : k.toNat ≤ 24) (h : ¬ i + k ≤ j) : j.toNat < i.toNat + k.toNat := by
  have := z.2.1; have := z.1; have := T.2.2.1
  have := mt UInt16.le_iff_toNat_le.2 h
  have e : (i + k).toNat = (i.toNat + k.toNat) % 65536 := UInt16.toNat_add ..
  omega
theorem Zeros.less_on (z : Zeros nm len i j) (T : Table nm len l) {k : UInt16} (hk : k.toNat ≤ 24) (h0 : 1 ≤ k.toNat) (h : i + k ≤ j) : (300 - ((i + k).toNat : Int)).toNat < (300 - (i.toNat : Int)).toNat := by
  have := z.on T hk h; omega
theorem Zeros.after (z : Zeros nm len i j) (T : Table nm len l) {k : UInt16} (hk : k.toNat ≤ 24) (h : i + k ≤ j) : Zeros nm len (i + k) j := by
  obtain ⟨e, a, -⟩ := z.on T hk h
  exact ⟨by omega, z.2.1, fun q x y => z.2.2 q (by omega) y⟩
/-- A round of the loop that writes 24 zeros. -/
theorem At.far (h : At nm len l old i most true paid c n out o) (hp : paid = false) (z : Zeros nm len i j) (h24 : i + 24 ≤ j) (n2 : (n.toNat : Int) ≤ 16) (n1 : 1 ≤ (n.toNat : Int)) (T : Table nm len l)
    (h1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = o.toInt.toNat then conv (c + if n.toNat < 32 then 65535 <<< UInt32.ofNat n.toNat else 0) else out.data[k]!)
    (h2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = (o + 1).toInt.toNat then conv ((c + if n.toNat < 32 then 65535 <<< UInt32.ofNat n.toNat else 0) >>> 8) else out1.data[k]!) :
    At nm len l old (i + 24) most true false ((c + if n.toNat < 32 then 65535 <<< UInt32.ofNat n.toNat else 0) >>> 16) n out2 (o + 2) := by
  subst hp
  obtain ⟨e, a, -⟩ := z.on T (k := 24) (by decide) h24
  have q := T.nums; have zj := z.2.1
  have n16 : (n + 16).toNat = n.toNat + 16 := by rw [UInt64.toNat_add]; show (_ + 16) % 2 ^ 64 = _; omega
  have F : At nm len l old (i + 24) most true false (c + if n.toNat < 32 then 65535 <<< UInt32.ofNat n.toNat else 0) (n + 16) out o := by
    refine ⟨?_, ?_, h.pos, h.one, h.keep, h.size⟩
    · rw [e, n16]
      exact counting_far h.said (added_of (n := n.toNat) (x := 65535) (m := 16) h.said.ok.1 (by decide) (by omega) (by omega)) (by show i.toNat + 24 ≤ _; change i.toNat + 24 ≤ _ at a; omega)
        fun k x y => z.2.2 k x (by change i.toNat + 24 ≤ _ at a; omega)
    · rw [e, n16, ← Nat.add_assoc]; exact h.room.far q.1
  have G := (F.flush h1 g1 h2 g2 T (UInt64.lt_iff_toNat_lt.2 (by rw [n16]; show 16 < _; omega))).1
  rwa [show n + 16 - 16 = n by rw [UInt64.add_sub_cancel]] at G
/-- There is room for it. -/
theorem At.far_two (h24 : i + 24 ≤ j) (h : At nm len l old i most true false c n out o) (z : Zeros nm len i j) (n1 : 1 ≤ (n.toNat : Int)) (T : Table nm len l) : o.toInt.toNat + 2 ≤ out.data.size := by
  obtain ⟨e, a, -⟩ := z.on T (k := 24) (by decide) h24
  have q := T.nums; have zj := z.2.1; have := h.one; have := h.pos; have s := h.size
  have r := h.room.far q.1
  rw [Nat.add_assoc] at r
  have := r.two (n := len.toNat) ⟨by omega, by omega⟩ (by omega) (by change i.toNat + 24 ≤ _ at a; omega) (by omega)
  omega
theorem Waits.of (z : Zeros nm len i j) (T : Table nm len l) (h : ¬ i + 24 ≤ j) (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) : Waits i j n := by
  have q := z.off T (k := 24) (by decide) h
  change j.toNat < i.toNat + 24 at q
  exact ⟨by omega, by omega, q⟩
/-- A round of the loop that writes three zeros. -/
theorem At.three (h : At nm len l old i most true false c n out o) (z : Zeros nm len i j) (h3 : i + 3 ≤ j) (w : Waits i j n) (T : Table nm len l) :
    At nm len l old (i + 3) most true false (c + if n.toNat < 32 then 3 <<< UInt32.ofNat n.toNat else 0) (n + 2) out o ∧ Waits (i + 3) j (n + 2) := by
  obtain ⟨e, a, -⟩ := z.on T (k := 3) (by decide) h3
  change (i + 3).toNat = i.toNat + 3 at e; change i.toNat + 3 ≤ _ at a
  obtain ⟨w1, w2, w3⟩ := w
  have q := T.nums; have zj := z.2.1
  have m := two_more (n := n) (by omega)
  refine ⟨⟨?_, ?_, h.pos, h.one, h.keep, h.size⟩, by omega, by omega, by omega⟩
  · rw [e, m]; exact h.said.three (added_of (n := n.toNat) (m := 2) (x := 3) h.said.ok.1 (by decide) (by omega) (by omega)) (by omega) fun k x y => z.2.2 k x (by omega)
  · rw [e, m, ← Nat.add_assoc]; exact h.room.three q.1
/-- The last zeros. -/
theorem At.last (h : At nm len l old i most true false c n out o) (z : Zeros nm len i j) (h3 : ¬ i + 3 ≤ j) (w : Waits i j n) (T : Table nm len l) :
    At nm len l old j most false true (c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) (n + 2) out o ∧ (n + 2).toNat = n.toNat + 2 := by
  have q := z.off T (k := 3) (by decide) h3
  change j.toNat < i.toNat + 3 at q
  obtain ⟨w1, w2, w3⟩ := w
  have p := T.nums; have zj := z.2.1; have a := z.1
  have m := two_more (n := n) (by omega)
  have e : (conv (j - i) : UInt32).toNat = j.toNat - i.toNat := by rw [u16_32]; exact UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 a)
  refine ⟨⟨?_, ?_, h.pos, h.one, h.keep, h.size⟩, m⟩
  · have q' := added_of (n := n.toNat) (m := 2) (x := conv (j - i)) (c := c) (bs := ((nb out).take o.toInt.toNat).drop old.data.size) h.said.ok.1 (by rw [e]; show _ < 4; omega) (by omega) (by omega)
    rw [e] at q'
    rw [m]; exact h.said.last q' a (by omega) (by omega) z.2.2
  · rw [m, ← Nat.add_assoc]; exact h.room.last a
theorem Mid.none {j' : UInt16} {c' : UInt32} {n' : UInt64} {o' : Int64} {out' : Slice UInt8} (e : ¬ prev = true) (h : At nm len l old i most prev false c n out o) (e1 : j' = i) (e2 : c' = c) (e3 : n' = n) (e4 : o' = o) (e5 : out' = out)
    (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) : Mid nm len l old j' most c' n' out' o' := by
  subst e1 e2 e3 e4 e5
  obtain rfl : prev = false := by simpa using e
  exact ⟨by omega, by omega, false, h, Or.inl rfl⟩
theorem Mid.stay {j' : UInt16} {c' : UInt32} {n' : UInt64} {o' : Int64} {out' : Slice UInt8} (e2 : c' = c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) (e1 : j' = j) (e3 : n' = n + 2) (e4 : o' = o) (e5 : out' = out)
    (h : At nm len l old i most true false c n out o) (z : Zeros nm len i j) (h3 : ¬ i + 3 ≤ j) (w : Waits i j n) (h16 : ¬ 16 < n + 2) (h1 : 1 < most) (x0 : ¬ nm.data[(conv j : Int64).toInt.toNat]! = 0) (T : Table nm len l) :
    Mid nm len l old j' most c' n' out' o' := by
  subst e1 e2 e3 e4 e5
  obtain ⟨a, m⟩ := h.last z h3 w T
  have := mt UInt64.lt_iff_toNat_lt.2 h16
  have q := z.lt h h1 T
  exact ⟨by omega, by change ¬ 16 < _ at this; omega, true, a, Or.inr fun x => x0 (Int16.toInt_inj.1 ((norm_at T q).symm.trans x))⟩
theorem last_two (h : At nm len l old i most true false c n out o) (z : Zeros nm len i j) (h3 : ¬ i + 3 ≤ j) (w : Waits i j n) (h16 : 16 < n + 2) (T : Table nm len l) : o.toInt.toNat + 2 ≤ out.data.size :=
  (h.last z h3 w T).1.two T h16
theorem Mid.flush {j' : UInt16} {c' : UInt32} {n' : UInt64} {o' : Int64} {out' : Slice UInt8} (e2 : c' = (c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) >>> 16) (e1 : j' = j) (e3 : n' = n + 2 - 16) (e4 : o' = o + 2) (e5 : out' = out2)
    (s2 : out2.data.size = out1.data.size) (s1 : out1.data.size = out.data.size) (h : At nm len l old i most true false c n out o)
    (g1 : ∀ k : Nat, out1.data[k]! = if k = o.toInt.toNat then conv (c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) else out.data[k]!)
    (g2 : ∀ k : Nat, out2.data[k]! = if k = (o + 1).toInt.toNat then conv ((c + if n.toNat < 32 then conv (j - i) <<< UInt32.ofNat n.toNat else 0) >>> 8) else out1.data[k]!)
    (z : Zeros nm len i j) (h3 : ¬ i + 3 ≤ j) (w : Waits i j n) (h16 : 16 < n + 2) (h1 : 1 < most) (x0 : ¬ nm.data[(conv j : Int64).toInt.toNat]! = 0) (T : Table nm len l) :
    Mid nm len l old j' most c' n' out' o' := by
  subst e1 e2 e3 e4 e5
  obtain ⟨a, m⟩ := h.last z h3 w T
  have q := z.lt h h1 T
  have w2 := w.2.1
  obtain ⟨b, k⟩ := a.flush s1 g1 s2 g2 T h16
  have h16 : 16 < (n + 2).toNat := UInt64.lt_iff_toNat_lt.1 h16
  exact ⟨by omega, by omega, true, b, Or.inr fun x => x0 (Int16.toInt_inj.1 ((norm_at T q).symm.trans x))⟩
theorem Mid.lt (h : Mid nm len l old i most c n out o) (h1 : 1 < most) (T : Table nm len l) : i.toNat < len.toNat := by
  obtain ⟨-, -, b, a, -⟩ := h
  exact (Zeros.none a T).lt a h1 T
theorem Mid.index (h : Mid nm len l old i most c n out o) (h1 : 1 < most) (T : Table nm len l) : 0 ≤ (conv i : Int64).toInt ∧ (conv i : Int64).toInt < nm.data.size := index_at T (h.lt h1 T)
/-- One number. `y` is what Go adds, `n'` how many bits wait then, and `r` what is left. -/
theorem Mid.number (h : Mid nm len l old i most c n out o) {y : Int16} {n' : UInt64}
    (hy : t ≤ nm.data[(conv i : Int64).toInt.toNat]! + 1 ∧ y = nm.data[(conv i : Int64).toInt.toNat]! + 1 + (2 * t - 1 - most) ∨ ¬ t ≤ nm.data[(conv i : Int64).toInt.toNat]! + 1 ∧ y = nm.data[(conv i : Int64).toInt.toNat]! + 1)
    (hn : y < 2 * t - 1 - most ∧ n' = n + m - 1 ∨ ¬ y < 2 * t - 1 - most ∧ n' = n + m)
    (hr : nm.data[(conv i : Int64).toInt.toNat]! < 0 ∧ r = most + nm.data[(conv i : Int64).toInt.toNat]! ∨ ¬ nm.data[(conv i : Int64).toInt.toNat]! < 0 ∧ r = most - nm.data[(conv i : Int64).toInt.toNat]!)
    (h1 : 1 < most) (pw : Power t m) (t1 : t.toInt ≤ most.toInt) (t2 : most.toInt < 2 * t.toInt) (T : Table nm len l) :
    At nm len l old (i + 1) r (decide (y = 1)) false (c + if n.toNat < 32 then conv y <<< UInt32.ofNat n.toNat else 0) n' out o ∧ 1 ≤ r.toInt ∧ r.toInt < 2 * t.toInt ∧ 1 ≤ n'.toNat ∧ n'.toNat ≤ 32 ∧ i.toNat < 53 := by
  have hi := h.lt h1 T
  obtain ⟨n1, n2, b, a, nz⟩ := h
  have g := a.said; have ro := a.room
  obtain ⟨L5, L9, len', -, b512⟩ := T.nums
  have v : Valid l.toNat (pl nm len) := T.2.2.2.1
  have w := T.2.2.1
  obtain ⟨k, k9, tk, mk⟩ := pw
  have e := norm_at T hi
  generalize nm.data[(conv i : Int64).toInt.toNat]! = p at *
  have hi' : i.toNat < (pl nm len).length := by omega
  have ge : -1 ≤ (pl nm len).getD i.toNat 0 := v.ge _
  have fit := v.first_fit hi'
  have left : most.toInt.toNat + first (pl nm len) i.toNat = 2 ^ l.toNat + 1 := g.left
  rw [e] at ge fit
  have h1 : 1 < most.toInt := lt16.1 h1
  have hc : cells p.toInt = if p.toInt = -1 then 1 else p.toInt.toNat := rfl
  have pk := Nat.two_pow_pos k
  have cp : p.toInt ≤ 512 := by split at hc <;> omega
  have o1 : (1 : Int16).toInt = 1 := rfl
  have a1 : (p + 1).toInt = p.toInt + 1 := by rw [add16, o1] <;> rw [o1] <;> omega
  have a2 : (2 * t).toInt = 2 * t.toInt := twice (by omega) (by omega)
  have a3 : (2 * t - 1).toInt = 2 * t.toInt - 1 := by rw [sub16, a2, o1] <;> rw [a2, o1] <;> omega
  have a4 : (2 * t - 1 - most).toInt = 2 * t.toInt - 1 - most.toInt := by rw [sub16, a3] <;> rw [a3] <;> omega
  have r1 : r.toInt.toNat = most.toInt.toNat - cells p.toInt ∧ 1 ≤ r.toInt ∧ r.toInt ≤ most.toInt := by
    rcases hr with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have q : p.toInt < 0 := lt16.1 q
      rw [add16 (by omega) (by omega)]; split at hc <;> omega
    · have q : ¬ p.toInt < 0 := fun x => q (lt16.2 x)
      rw [sub16 (by omega) (by omega)]; split at hc <;> omega
  have yv : y.toInt.toNat = (let max := 2 * 2 ^ k - 1 - most.toInt.toNat; let u := (p.toInt + 1).toNat; if 2 ^ k ≤ u then u + max else u) ∧ 0 ≤ y.toInt ∧ y.toInt ≤ 1600 := by
    dsimp only
    rcases hy with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have q := Int16.le_iff_toInt_le.1 q
      rw [a1] at q
      have y1 : (p + 1 + (2 * t - 1 - most)).toInt = p.toInt + 1 + (2 * t.toInt - 1 - most.toInt) := by rw [add16, a1, a4] <;> rw [a1, a4] <;> omega
      rw [ite_eq_left (by omega), y1]; omega
    · have q := mt Int16.le_iff_toInt_le.2 q
      rw [a1] at q
      rw [ite_eq_right (by omega), a1]; omega
  have mn : (n + m).toNat = n.toNat + (k + 1) := by rw [UInt64.toNat_add, mk]; omega
  obtain ⟨q, nv, q1⟩ : ∃ q, n'.toNat = n.toNat + q ∧ q = if y.toInt.toNat < 2 * 2 ^ k - 1 - most.toInt.toNat then k else k + 1 := by
    rcases hn with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have z := lt16.1 z
      rw [a4] at z
      exact ⟨k, by rw [show n + m - 1 = n + m - UInt64.ofNat 1 from rfl, sub64 (by decide) (by omega), mn]; omega, (ite_eq_left (by omega)).symm⟩
    · have z := mt lt16.2 z
      rw [a4] at z
      exact ⟨k + 1, mn, (ite_eq_right (by omega)).symm⟩
  have one : (y = 1) ↔ p.toInt = 0 := by
    rw [← Int16.toInt_inj, o1]
    have yv := yv
    have k0 : k = 0 → False := by rintro rfl; simp only [Nat.pow_zero] at *; omega
    have k2 : 2 ≤ 2 ^ k := by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := Nat.pos_of_ne_zero k0; omega⟩; rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
    dsimp only at yv
    split at yv <;> omega
  have lt : y.toInt.toNat < 2 ^ q := by
    have := (Zstd.Input.number_bits (most := most.toInt.toNat) (v := (p.toInt + 1).toNat) (k := k) (by omega) (by omega) (by split at hc <;> omega)).2
    dsimp only at this yv
    rw [← yv.1, ← q1] at this; exact this
  have cy : (conv y : UInt32).toNat = y.toInt.toNat := conv16i_32 yv.2.1
  have s1 : (i + 1).toNat = i.toNat + 1 := next (by omega)
  have q10 : q ≤ 10 := by rw [q1]; split <;> omega
  have ad := added_of (n := n.toNat) (m := q) (x := conv y) (c := c) (bs := ((nb out).take o.toInt.toNat).drop old.data.size) g.ok.1 (by rw [cy]; exact lt) (by omega) (by omega)
  rw [cy, ← nv] at ad
  have st := g.number (k := k) v hi' e (by omega) (by omega) (by omega) ad yv.1 q1
  have sq := ro.number (k := k) (n := q) (x := y.toInt.toNat) (p := p.toInt) L5 (by rw [e] at nz; exact nz) ge (by split at hc <;> omega) (by omega) (by omega) (by omega) yv.1 q1
  have de : decide (y = 1) = decide (p.toInt = 0) := by rw [decide_eq_decide]; exact one
  refine ⟨⟨?_, ?_, a.pos, r1.2.1, a.keep, a.size⟩, r1.2.1, by omega, by omega, by omega, by omega⟩
  · rw [s1, r1.1, de]; exact st
  · rw [s1, r1.1, de, nv, ← Nat.add_assoc]; exact sq
theorem halves : ∀ j : Fin 9, (Int16.ofNat (2 ^ (j.val + 1))).toInt = ((2 ^ (j.val + 1) : Nat) : Int) ∧ (Int16.ofNat (2 ^ (j.val + 1)) >>> 1).toInt = ((2 ^ j.val : Nat) : Int) := by decide +kernel
/-- The threshold is halved until it fits what is left. -/
theorem Power.half (pw : Power t m) (h : r < t) (h1 : 1 ≤ r.toInt) : Power (t >>> 1) (m - 1) ∧ r.toInt < 2 * (t >>> 1).toInt ∧ (t >>> 1).toInt.toNat < t.toInt.toNat := by
  obtain ⟨k, k9, tk, mk⟩ := pw
  have h := lt16.1 h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => simp at tk; omega
    | succ j => exact ⟨j, rfl⟩
  have f := halves ⟨j, by omega⟩
  dsimp only at f
  obtain rfl : t = Int16.ofNat (2 ^ (j + 1)) := Int16.toInt_inj.1 (tk.trans f.1.symm)
  have e := f.2
  have p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have pj := Nat.two_pow_pos j
  exact ⟨⟨j, by omega, e, by rw [show m - 1 = m - UInt64.ofNat 1 from rfl, sub64 (by decide) (by omega), mk]; rfl⟩, by omega, by omega⟩

/-! ### The end -/
/-- After the last number, all codes are written, and there is room for two bytes. -/
theorem At.done (h : At nm len l old i most prev false c n out o) (T : Table nm len l) (h1 : ¬ 1 < most) :
    i.toNat = len.toNat ∧ Counting l.toNat (pl nm len) (pl nm len).length 1 false ⟨c.toNat, n.toNat, ((nb out).take o.toInt.toNat).drop old.data.size⟩ ∧ o.toInt.toNat + 2 ≤ out.data.size := by
  have q := mt lt16.2 h1
  have q' := h.one
  have m1 : most.toInt.toNat = 1 := by change ¬ 1 < _ at q; omega
  have g := h.said; have ro := h.room; have s := h.size; have p := h.pos; have N := T.nums
  rw [m1] at g ro
  have hp : prev = false := by
    cases prev with
    | false => rfl
    | true => have := g.more rfl; omega
  subst hp
  have a : i.toNat = (pl nm len).length := g.all T.2.2.2.1 T.2.2.2.2
  have a' : i.toNat = len.toNat := by omega
  refine ⟨a', by rw [← a]; exact g, ?_⟩
  rw [a'] at ro
  have := ro.two_end ⟨N.1, N.2.1⟩ (Nat.le_refl _)
  omega
theorem bytes_take {c k : Nat} (h : k ≤ 2) : (bytes c 2).take k = bytes c k := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals rfl
/-- How far the last bits go. -/
theorem At.stop (h : At nm len l old i most prev false c n out o) (T : Table nm len l) (h1 : ¬ 1 < most) (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16) :
    (o + conv ((n + 7) / 8)).toInt = o.toInt + ((n.toNat + 7) / 8 : Nat) ∧ (n.toNat + 7) / 8 ≤ 2 := by
  have := (h.done T h1).2.2; have := out.size_lt; have := h.pos
  have e : ((n + 7) / 8).toNat = (n.toNat + 7) / 8 := by rw [UInt64.toNat_div, UInt64.toNat_add]; show (_ + 7) % 2 ^ 64 / 8 = _; omega
  refine ⟨?_, by omega⟩
  rw [Int64.toInt_add, conv64_i (by omega), e, Int.bmod_eq_of_le] <;> omega
theorem Tabled.of (h : At nm len l old i most prev false c n out o) (T : Table nm len l) (h1 : ¬ 1 < most) (n1 : 1 ≤ (n.toNat : Int)) (n2 : (n.toNat : Int) ≤ 16)
    (s1 : out1.data.size = out.data.size) (g1 : ∀ k : Nat, out1.data[k]! = if k = o.toInt.toNat then conv c else out.data[k]!)
    (s2 : out2.data.size = out1.data.size) (g2 : ∀ k : Nat, out2.data[k]! = if k = (o + 1).toInt.toNat then conv (c >>> 8) else out1.data[k]!)
    {a : Slice UInt8} (sa : (a.data.size : Int) = (o + conv ((n + 7) / 8)).toInt - (0 : Int64).toInt) (ga : ∀ k : Nat, k < a.data.size → a.data[k]! = out2.data[((0 : Int64)).toInt.toNat + k]!) :
    Tabled nm len l old a := by
  obtain ⟨-, g, r⟩ := h.done T h1
  obtain ⟨e, k2⟩ := h.stop T h1 n1 n2
  have p := h.pos; have s := h.size; have z := out.size_lt
  have o1 : (o + 1).toInt = o.toInt + 1 := by rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  have two := put_two s1 g1 s2 (by rw [show (o + 1).toInt.toNat = o.toInt.toNat + 1 by omega] at g2; exact g2) r
  rw [e] at sa
  have sz : a.data.size = o.toInt.toNat + (n.toNat + 7) / 8 := by change _ = _ - (0 : Int) at sa; omega
  have na : nb a = (nb out).take o.toInt.toNat ++ bytes c.toNat ((n.toNat + 7) / 8) := by
    have : nb a = ((nb out2).take (o.toInt.toNat + 2)).take (o.toInt.toNat + (n.toNat + 7) / 8) := by
      refine List.ext_getElem (by rw [List.length_take, List.length_take, nb_len, nb_len]; omega) fun k x y => ?_
      have hk : k < a.data.size := by simpa using x
      rw [List.getElem_take, List.getElem_take, get_list hk, ga k hk, get_list (by omega), show (0 : Int64).toInt.toNat + k = k from Nat.zero_add k]
    rw [this, two, List.take_append, List.take_of_length_le (by rw [List.length_take, nb_len]; omega), show o.toInt.toNat + (n.toNat + 7) / 8 - ((nb out).take o.toInt.toNat).length = (n.toNat + 7) / 8 by rw [List.length_take, nb_len]; omega, bytes_take k2]
  have sp : (nb out).take o.toInt.toNat = nb old ++ ((nb out).take o.toInt.toNat).drop old.data.size := by
    have k := h.keep
    conv => lhs; rw [← List.take_append_drop old.data.size ((nb out).take o.toInt.toNat)]
    rw [List.take_take, Nat.min_eq_left (by omega), k]
  refine ⟨((nb out).take o.toInt.toNat).drop old.data.size ++ bytes c.toNat ((n.toNat + 7) / 8), by rw [na, ← List.append_assoc, ← sp], (g.done T.2.2.2.1 rfl).1, ?_⟩
  rw [List.length_append, List.length_drop, List.length_take, nb_len, bytes_length]; omega
end Bridge.Writing
