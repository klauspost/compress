import Zstd.Tac
import Zstd.Spec.Exec
/-! Copies in memory, and what they are in the output that the format defines. -/
namespace Zstd.Copy
open Zstd.Asm Zstd.Seq

/-- `m'` is `m` below `q`, and has the `n` bytes `f` from `q` on. -/
structure Cp (m m' : Nat → Asm.Byte) (q n : Nat) (f : Nat → Asm.Byte) : Prop where
  old : ∀ i, i < q → m' i = m i
  new : ∀ j, j < n → m' (q + j) = f j
theorem Cp.nil {m : Nat → Asm.Byte} {q f} : Cp m m q 0 f := ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Cp.less {m m' : Nat → Asm.Byte} {q n k f} (h : Cp m m' q n f) (l : k ≤ n) : Cp m m' q k f := ⟨h.old, fun j hj => h.new j (by omega)⟩
theorem Cp.congr {m m' : Nat → Asm.Byte} {q n f g} (h : Cp m m' q n f) (e : ∀ j, j < n → f j = g j) : Cp m m' q n g := ⟨h.old, fun j hj => (h.new j hj).trans (e j hj)⟩
/-- A copy, and one right behind it. -/
theorem Cp.trans {m m' m'' : Nat → Asm.Byte} {q n k f} (h : Cp m m' q n f) (h' : Cp m' m'' (q + n) k fun j => f (n + j)) : Cp m m'' q (n + k) f :=
  ⟨fun i hi => (h'.old i (by omega)).trans (h.old i hi), fun j hj => by
    by_cases c : j < n
    · exact (h'.old _ (by omega)).trans (h.new j c)
    · have := h'.new (j - n) (by omega)
      rwa [show q + n + (j - n) = q + j by omega, show n + (j - n) = j by omega] at this⟩
/-- One more store, that begins at byte `i` of the copy or before its end. -/
theorem Cp.put {m m' : Nat → Asm.Byte} {q n i w f v} (h : Cp m m' q n f) (l : i ≤ n) (hv : ∀ j, j < w → byteOf v j = f (i + j)) {a : Nat} (e : a = q + i) :
    Cp m (Asm.put m' a w (byteOf v)) q (i + w) f := by
  subst e
  refine ⟨fun k hk => ?_, fun j hj => ?_⟩ <;> simp only [Asm.put]
  · rw [ite_eq_right (by omega)]; exact h.old k hk
  · by_cases c : i ≤ j
    · rw [ite_eq_left (by omega), hv _ (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega)]; exact h.new j (by omega)
theorem byteOf_le (m : Nat → Asm.Byte) : ∀ (w a j : Nat), j < w → byteOf (le m a w) j = m (a + j)
  | w + 1, a, 0, _ => by
    simp only [byteOf, le_succ, Nat.pow_zero, Nat.div_one]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; have := (m a).isLt; simp only [Nat.add_zero]; omega
  | w + 1, a, j + 1, h => by
    have := byteOf_le m w (a + 1) j (by omega)
    rw [show a + (j + 1) = a + 1 + j by omega, ← this]
    simp only [byteOf, le_succ]
    rw [show 256 ^ (j + 1) = 256 * 256 ^ j by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.div_div_eq_div_mul,
      show ((m a).toNat + 256 * le m (a + 1) w) / 256 = le m (a + 1) w by have := (m a).isLt; omega]
/-- The low byte of a register, which got one byte from memory. -/
theorem byteOf_low8 (m : Nat → Asm.Byte) (a x : Nat) : ∀ j, j < 1 → byteOf (x / 256 * 256 + le m a 1) j = m (a + j) := by
  intro j hj; obtain rfl : j = 0 := by omega
  simp only [byteOf, le_one, Nat.pow_zero, Nat.div_one, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; have := (m a).isLt; omega

/-- A match in the output, which has what lies before it, from `a` on. `k` more bytes are what lies `k` or more bytes before them. -/
theorem Cp.rep {m m' m'' : Nat → Asm.Byte} {q i k a off : Nat} (h : Cp m m' q i fun j => m' (a + j)) (e : a + off = q) (l : k ≤ off) (o : ∀ x, x < q + i → m'' x = m' x)
    (n : ∀ j, j < k → m'' (q + i + j) = m' (a + i + j)) : Cp m m'' q (i + k) fun j => m'' (a + j) :=
  ⟨fun x hx => (o x (by omega)).trans (h.old x hx), fun j hj => by
    rw [o (a + j) (by omega)]
    by_cases c : j < i
    · rw [o _ (by omega)]; exact h.new j c
    · have := n (j - i) (by omega)
      rwa [show q + i + (j - i) = q + j by omega, show a + i + (j - i) = a + j by omega] at this⟩
theorem Cp.rep1 {m m' : Nat → Asm.Byte} {q i k a off w v : Nat} (h : Cp m m' q i fun j => m' (a + j)) (e : a + off = q) (l : k ≤ off) (hw : k ≤ w)
    (hv : ∀ j, j < w → byteOf v j = m' (a + i + j)) : Cp m (Asm.put m' (q + i) w (byteOf v)) q (i + k) fun j => Asm.put m' (q + i) w (byteOf v) (a + j) :=
  h.rep e l (fun x hx => by simp only [Asm.put]; rw [ite_eq_right (by omega)]) fun j hj => by
    simp only [Asm.put]; rw [ite_eq_left (by omega), show q + i + j - (q + i) = j by omega]; exact hv j (by omega)
/-- Two stores of 16 bytes. -/
theorem Cp.rep2 {m m' : Nat → Asm.Byte} {q i k a off v v' : Nat} (h : Cp m m' q i fun j => m' (a + j)) (e : a + off = q) (l : k ≤ off) (hw : k ≤ 32)
    (hv : ∀ j, j < 16 → byteOf v j = m' (a + i + j)) (hv' : ∀ j, j < 16 → byteOf v' j = m' (a + i + 16 + j)) :
    Cp m (Asm.put (Asm.put m' (q + i) 16 (byteOf v)) (q + i + 16) 16 (byteOf v')) q (i + k)
      fun j => Asm.put (Asm.put m' (q + i) 16 (byteOf v)) (q + i + 16) 16 (byteOf v') (a + j) :=
  h.rep e l (fun x hx => by simp only [Asm.put]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]) fun j hj => by
    simp only [Asm.put]
    by_cases c : j < 16
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), show q + i + j - (q + i) = j by omega]; exact hv j c
    · rw [ite_eq_left (by omega), show q + i + j - (q + i + 16) = j - 16 by omega, hv' _ (by omega)]; congr 1; omega

/-! ### The output -/
/-- The bytes of `o` are the first of `V`. -/
def Is (V : Nat → Asm.Byte) (o : List Asm.Byte) : Prop := ∀ i, i < o.length → o.getD i 0 = V i
/-- `V'` is `V` up to `t`, and then has a match. -/
structure Mat (V V' : Nat → Asm.Byte) (t off n : Nat) : Prop where
  old : ∀ i, i < t → V' i = V i
  new : ∀ j, j < n → V' (t + j) = V' (t + j - off)
theorem Is.old {V V' : Nat → Asm.Byte} {o} (h : Is V o) (e : ∀ i, i < o.length → V' i = V i) : Is V' o := fun i hi => (h i hi).trans (e i hi).symm
theorem Is.append {V : Nat → Asm.Byte} {o l} (h : Is V o) (e : ∀ j, j < l.length → l.getD j 0 = V (o.length + j)) : Is V (o ++ l) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases c : i < o.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left c, ← List.getD_eq_getElem?_getD]; exact h i c
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, e _ (by omega)]; congr 1; omega
theorem copy_len (off : Nat) : ∀ (n : Nat) (o : List Asm.Byte), (Seq.copy off n o).length = o.length + n
  | 0, _ => rfl
  | n + 1, o => by rw [Seq.copy, copy_len off n]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
theorem copy_is {V : Nat → Asm.Byte} {off : Nat} (h1 : 1 ≤ off) : ∀ {n o}, Is V o → off ≤ o.length → (∀ j, j < n → V (o.length + j) = V (o.length + j - off)) →
    Is V (Seq.copy off n o)
  | 0, _, h, _, _ => h
  | n + 1, o, h, l, e => by
    have e0 := e 0 (by omega)
    rw [Nat.add_zero] at e0
    rw [Seq.copy]
    refine copy_is h1 (h.append fun j hj => ?_) (by rw [List.length_append]; omega) fun j hj => ?_
    · obtain rfl : j = 0 := by simpa using hj
      rw [Nat.add_zero, e0]; exact h _ (by omega)
    · have := e (j + 1) (by omega)
      simp only [List.length_append, List.length_cons, List.length_nil]
      rwa [show o.length + (0 + 1) + j = o.length + (j + 1) by omega]
theorem Mat.is {V V' : Nat → Asm.Byte} {off n o} (M : Mat V V' o.length off n) (h : Is V o) (h1 : 1 ≤ off) (l : off ≤ o.length) : Is V' (Seq.copy off n o) :=
  copy_is h1 (h.old M.old) l M.new

/-- What came before and the output, as one: `h` bytes from `a` on in `mh`, and then the output, from `b` on in `m`. -/
def view (mh : Nat → Asm.Byte) (a h : Nat) (m : Nat → Asm.Byte) (b i : Nat) : Asm.Byte := if i < h then mh (a + i) else m (b + (i - h))
theorem view_at (mh : Nat → Asm.Byte) (a h : Nat) (m : Nat → Asm.Byte) (b k : Nat) : view mh a h m b (h + k) = m (b + k) := by
  simp only [view]; rw [ite_eq_right (by omega)]; congr 1; omega
variable {mh m m' : Nat → Asm.Byte} {a h b t n off v : Nat} {f : Nat → Asm.Byte}
theorem view_old (e : ∀ i, i < b + t → m' i = m i) : ∀ i, i < h + t → view mh a h m' b i = view mh a h m b i := by
  intro i hi; simp only [view]; split
  · rfl
  · exact e _ (by omega)
/-- A match that begins in the output. The copy may read what it has just written. -/
theorem mat_out (l : off ≤ t) (c : Cp m m' (b + t) n fun j => m' (b + t - off + j)) : Mat (view mh a h m b) (view mh a h m' b) (h + t) off n := by
  refine ⟨view_old c.old, fun j hj => ?_⟩
  simp only [view]; rw [ite_eq_right (by omega), ite_eq_right (by omega), show b + (h + t + j - h) = b + t + j by omega, c.new j hj]; congr 1; omega
/-- A copy from before the output: a whole match, or the first part of one. -/
theorem mat_his (hv : off = t + v) (l : v ≤ h) (hn : n ≤ v) (c : Cp m m' (b + t) n fun j => mh (a + h - v + j)) :
    Mat (view mh a h m b) (view mh a h m' b) (h + t) off n := by
  refine ⟨view_old c.old, fun j hj => ?_⟩
  simp only [view]; rw [ite_eq_right (by omega), ite_eq_left (by omega), show b + (h + t + j - h) = b + t + j by omega, c.new j hj]; congr 1; omega
theorem Mat.trans {V V' V'' : Nat → Asm.Byte} {t n k off : Nat} (x : Mat V V' t off n) (y : Mat V' V'' (t + n) off k) (h1 : 1 ≤ off) : Mat V V'' t off (n + k) := by
  refine ⟨fun i hi => (y.old i (by omega)).trans (x.old i hi), fun j hj => ?_⟩
  by_cases c : j < n
  · rw [y.old _ (by omega), y.old _ (by omega)]; exact x.new j c
  · have := y.new (j - n) (by omega); rwa [show t + n + (j - n) = t + j by omega] at this
end Zstd.Copy
