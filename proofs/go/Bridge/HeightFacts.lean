import Bridge.WrittenShare
/-! How huff0's `setMaxHeight` limits the lengths of a code to `L`: it cuts the longer ones, and then pays for that with shorter codes, until the lengths fill
the table again. `cost` is what is still owed, in entries of the table. If it pays too much, it gives the rest back. -/
namespace Zstd.Written
/-- How many of the first `n` symbols have a code of `L` bits. -/
abbrev full (L : Nat) (d : Nat → Nat) (n : Nat) : Nat := upto (fun x => if d x = L then 1 else 0) n
/-- How many entries the first `n` symbols need. -/
abbrev need (L : Nat) (d : Nat → Nat) (n : Nat) : Nat := upto (fun x => 2 ^ (L - d x)) n
/-- What `rankLast` holds for a length that no symbol has. -/
def none' : Nat := 0xF0F0F0F0
/-- `r i` is the last symbol with a code of `L - i` bits, for each `i` from 1 to `L - 1`. -/
def Lasts (L k : Nat) (d r : Nat → Nat) : Prop := ∀ i, 1 ≤ i → i < L →
  (r i = none' ∧ ∀ x, x ≤ k → d x ≠ L - i) ∨ (r i ≤ k ∧ d (r i) = L - i ∧ ∀ x, r i < x → x ≤ k → d x ≠ L - i)
/-- The symbols `0` to `k`, in the order of their codes' lengths. Those behind `n` have `L` bits. -/
structure Owed (L k : Nat) (d r : Nat → Nat) (n : Nat) (cost : Int) : Prop where
  order : ∀ x y, x ≤ y → y ≤ k → d x ≤ d y
  range : ∀ x, x ≤ k → 1 ≤ d x ∧ d x ≤ L
  sum : (need L d (k + 1) : Int) = 2 ^ L + cost
  many : cost < full L d (k + 1) ∧ -cost < full L d (k + 1)
  lasts : Lasts L k d r
  behind : 0 < cost ∨ r 1 = none' → ∀ x, n < x → x ≤ k → d x = L
  less : cost < 0 → ∃ x, x ≤ k ∧ d x < L
variable {L k n p i B D m : Nat} {d d' r r' : Nat → Nat} {cost : Int}
theorem need_mul (h : ∀ x, x < n → d x ≤ L) : need (L + B) d n = need L d n * 2 ^ B := by
  induction n with
  | zero => simp [need, upto]
  | succ n ih =>
    have := h n (by omega)
    show need (L + B) d n + 2 ^ (L + B - d n) = (need L d n + 2 ^ (L - d n)) * 2 ^ B
    rw [ih fun x hx => h x (by omega), Nat.add_mul, ← Nat.pow_add]; congr 2; omega
/-- Codes that are longer than `L` are cut. That costs less than one entry for each. -/
theorem cut_cost (hd : ∀ x, d' x = min (d x) L) (hD : ∀ x, x < n → d x ≤ L + B) (hB : 1 ≤ B) :
    need (L + B) d n ≤ need (L + B) d' n ∧ need (L + B) d' n + upto (fun x => if L < d x then 1 else 0) n ≤ need (L + B) d n + upto (fun x => if L < d x then 1 else 0) n * 2 ^ B := by
  induction n with
  | zero => simp [need, upto]
  | succ n ih =>
    have I := ih fun x hx => hD x (by omega)
    have b := hD n (by omega)
    show need (L + B) d n + 2 ^ (L + B - d n) ≤ need (L + B) d' n + 2 ^ (L + B - d' n) ∧
      need (L + B) d' n + 2 ^ (L + B - d' n) + (upto (fun x => if L < d x then 1 else 0) n + if L < d n then 1 else 0) ≤
      need (L + B) d n + 2 ^ (L + B - d n) + (upto (fun x => if L < d x then 1 else 0) n + if L < d n then 1 else 0) * 2 ^ B
    rw [Nat.add_mul]
    by_cases c : L < d n
    · rw [if_pos c, hd, Nat.min_eq_right (by omega), Nat.add_sub_cancel_left]
      have a : 2 ^ (L + B - d n) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
      have a' : 1 ≤ 2 ^ (L + B - d n) := Nat.one_le_two_pow
      omega
    · rw [if_neg c, hd, Nat.min_eq_left (by omega)]; omega
theorem full_of_cut (hd : ∀ x, d' x = min (d x) L) : upto (fun x => if L < d x then 1 else 0) n ≤ full L d' n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    show _ + _ ≤ full L d' n + _
    refine Nat.add_le_add ih ?_
    show (if L < d n then 1 else 0) ≤ if d' n = L then 1 else 0
    rw [hd]; by_cases c : L < d n
    · rw [if_pos c, if_pos (by omega)]; exact Nat.le_refl _
    · rw [if_neg c]; exact Nat.zero_le _
/-- What is owed after the cut, in entries of the smaller table: more than nothing, and less than one for each symbol with a code of `L` bits. -/
theorem owed_cut (hd : ∀ x, d' x = min (d x) L) (hD : ∀ x, x ≤ k → d x ≤ L + B) (hB : 1 ≤ B) (hk : d k = L + B) (sum : need (L + B) d (k + 1) = 2 ^ (L + B)) :
    ∃ q, need L d' (k + 1) = 2 ^ L + q ∧ need (L + B) d' (k + 1) = 2 ^ (L + B) + q * 2 ^ B ∧ 1 ≤ q ∧ q < full L d' (k + 1) := by
  have C := cut_cost (n := k + 1) hd (fun x hx => hD x (by omega)) hB
  have M := need_mul (B := B) (d := d') (L := L) (n := k + 1) fun x _ => by rw [hd]; omega
  have F := full_of_cut (n := k + 1) hd
  have t : 1 ≤ upto (fun x => if L < d x then 1 else 0) (k + 1) := by
    have := upto_single (f := fun x => if L < d x then 1 else 0) (n := k + 1) (k := k) (by omega)
    rw [if_pos (by omega)] at this; exact this
  have strict : need (L + B) d (k + 1) < need (L + B) d' (k + 1) := by
    have C' := cut_cost (n := k) hd (fun x hx => hD x (by omega)) hB
    show need (L + B) d k + 2 ^ (L + B - d k) < need (L + B) d' k + 2 ^ (L + B - d' k)
    have : 2 ^ (L + B - d k) < 2 ^ (L + B - d' k) := Nat.pow_lt_pow_right (by decide) (by rw [hd]; omega)
    omega
  rw [sum] at C strict; rw [M] at C strict; rw [Nat.pow_add] at C strict
  have P := Nat.two_pow_pos B
  have a : 2 ^ L < need L d' (k + 1) := Nat.lt_of_mul_lt_mul_right strict
  refine ⟨need L d' (k + 1) - 2 ^ L, by omega, by rw [M, Nat.pow_add, ← Nat.add_mul]; congr 1; omega, by omega, ?_⟩
  have b : (need L d' (k + 1) - 2 ^ L) * 2 ^ B < upto (fun x => if L < d x then 1 else 0) (k + 1) * 2 ^ B := by rw [Nat.sub_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right b; omega
/-- With so many symbols, not all codes are longer than `L`, if they fill a table. -/
theorem some_short (sum : need (L + B) d (k + 1) = 2 ^ (L + B)) (hk : k + 1 ≤ 2 ^ L) (hB : 1 ≤ B) : ∃ x, x ≤ k ∧ d x ≤ L := by
  refine Classical.byContradiction fun h => ?_
  have a : need (L + B) d (k + 1) ≤ (k + 1) * 2 ^ (B - 1) := upto_le fun x hx => Nat.pow_le_pow_right (by decide) (by
    have : ¬ d x ≤ L := fun c => h ⟨x, by omega, c⟩
    omega)
  have b := Nat.mul_le_mul_right (2 ^ (B - 1)) hk
  rw [← Nat.pow_add] at b
  have c : 2 ^ (L + (B - 1)) < 2 ^ (L + B) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega
/-- And after the cut not all have `L` bits. -/
theorem some_less (hk : k + 1 ≤ 2 ^ L) (sum : 2 ^ L < need L d (k + 1)) (hd : ∀ x, x ≤ k → d x ≤ L) : ∃ x, x ≤ k ∧ d x < L := by
  refine Classical.byContradiction fun h => ?_
  have a : need L d (k + 1) ≤ (k + 1) * 1 := upto_le fun x hx => by
    have := hd x (by omega)
    have : ¬ d x < L := fun c => h ⟨x, by omega, c⟩
    rw [show L - d x = 0 by omega]; exact Nat.le_refl _
  omega
/-- While something is owed, some symbol can get a longer code. -/
theorem Owed.short (O : Owed L k d r n cost) (hk : k + 1 ≤ 2 ^ L) (hs : k < none') (hc : 0 < cost) : ∃ i, 1 ≤ i ∧ i < L ∧ r i ≠ none' := by
  have S := O.sum
  have e : ((2 ^ L : Nat) : Int) = 2 ^ L := by simp
  obtain ⟨x, hx, lt⟩ := some_less hk (d := d) (by omega) fun x hx => (O.range x hx).2
  have R := O.range x hx
  refine ⟨L - d x, by omega, by omega, fun e => ?_⟩
  rcases O.lasts (L - d x) (by omega) (by omega) with ⟨_, h⟩ | ⟨h, _⟩
  · exact h x hx (by omega)
  · omega
/-- If no code has `L - i` bits for `i` below `m`, all but those of `L` bits need a multiple of `2^m` entries. -/
theorem need_split (h : ∀ x, x < n → d x ≤ L ∧ ∀ i, 1 ≤ i → i < m → d x ≠ L - i) (hm : 1 ≤ m) : ∃ q, need L d n = full L d n + q * 2 ^ m := by
  induction n with
  | zero => exact ⟨0, by simp [need, full, upto]⟩
  | succ n ih =>
    obtain ⟨q, e⟩ := ih fun x hx => h x (by omega)
    have H := h n (by omega)
    show ∃ q', need L d n + 2 ^ (L - d n) = full L d n + (if d n = L then 1 else 0) + q' * 2 ^ m
    by_cases c : d n = L
    · exact ⟨q, by rw [if_pos c, c, Nat.sub_self, e]; omega⟩
    · have : m ≤ L - d n := Classical.byContradiction fun g => H.2 (L - d n) (by omega) (by omega) (by omega)
      refine ⟨q + 2 ^ (L - d n - m), ?_⟩
      rw [if_neg c, e, Nat.add_mul, ← Nat.pow_add, show L - d n - m + m = L - d n by omega]; omega
theorem full_update (hp : p < n) (h : ∀ x, x ≠ p → d' x = d x) : full L d' n + (if d p = L then 1 else 0) = full L d n + if d' p = L then 1 else 0 :=
  upto_update (f := fun x => if d' x = L then 1 else 0) (g := fun x => if d x = L then 1 else 0) hp fun x hx => by rw [h x hx]
theorem need_update (hp : p < n) (h : ∀ x, x ≠ p → d' x = d x) : need L d' n + 2 ^ (L - d p) = need L d n + 2 ^ (L - d' p) :=
  upto_update (f := fun x => 2 ^ (L - d' x)) (g := fun x => 2 ^ (L - d x)) hp fun x hx => by rw [h x hx]
/-- The last symbol with a code of `L - i` bits gets one more. That pays `2^(i-1)`. It is not more than what is owed, or there is no code with a length between. -/
theorem Owed.pay (O : Owed L k d r n cost) (hs : k < none') (hc : 0 < cost) (h1 : 1 ≤ i) (hi : i < L) (hr : r i = p) (hp : p ≠ none')
    (small : (2 ^ (i - 1) : Int) ≤ cost ∨ ∀ j, 1 ≤ j → j < i → r j = none') (dp : d' p = d p + 1) (dx : ∀ x, x ≠ p → d' x = d x)
    (r1 : 2 ≤ i → r' (i - 1) = if r (i - 1) = none' then p else r (i - 1))
    (r2 : r' i = p - 1 ∧ 1 ≤ p ∧ d (p - 1) = L - i ∨ r' i = none' ∧ (p = 0 ∨ d (p - 1) ≠ L - i))
    (r3 : ∀ j, j ≠ i → j ≠ i - 1 → r' j = r j) : Owed L k d' r' n (cost - 2 ^ (i - 1)) := by
  obtain ⟨pk, pd, pl⟩ : p ≤ k ∧ d p = L - i ∧ ∀ x, p < x → x ≤ k → d x ≠ L - i := by
    rcases O.lasts i h1 hi with ⟨h, _⟩ | h
    · exact absurd (hr.symm.trans h) hp
    · rw [hr] at h; exact h
  have e : ((2 ^ (i - 1) : Nat) : Int) = 2 ^ (i - 1) := by simp
  have eL : ((2 ^ L : Nat) : Int) = 2 ^ L := by simp
  have two : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
  have one : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
  have N := need_update (L := L) (n := k + 1) (by omega : p < k + 1) dx
  have F := full_update (L := L) (n := k + 1) (by omega : p < k + 1) dx
  rw [dp, pd, show L - (L - i) = i by omega, show L - (L - i + 1) = i - 1 by omega, two] at N
  rw [dp, pd, if_neg (by omega)] at F
  have f1 : full L d (k + 1) ≤ full L d' (k + 1) := by omega
  have S := O.sum; have M := O.many
  refine ⟨fun x y h h' => ?_, fun x h => ?_, by omega, ?_, fun j a b => ?_, fun _ x h h' => ?_, fun h => ⟨p, pk, ?_⟩⟩
  · by_cases a : y = p
    · subst a
      by_cases b : x = y
      · subst b; exact Nat.le_refl _
      · rw [dx x b, dp]; have := O.order x y h h'; omega
    · rw [dx y a]
      by_cases b : x = p
      · subst b; rw [dp]; have := O.order x y h h'; have := pl y (by omega) h'; omega
      · rw [dx x b]; exact O.order x y h h'
  · by_cases a : x = p
    · subst a; rw [dp]; omega
    · rw [dx x a]; exact O.range x h
  · by_cases c : (2 ^ (i - 1) : Int) ≤ cost
    · by_cases a : i = 1
      · subst a; rw [if_pos (by omega)] at F; simp at c ⊢; omega
      · omega
    · have z := small.resolve_left c
      obtain ⟨q, Q⟩ := need_split (L := L) (d := d) (n := k + 1) (m := i) (fun x hx => ⟨(O.range x (by omega)).2, fun j a b => by
        rcases O.lasts j a (by omega) with h | h
        · exact h.2 x (by omega)
        · rw [z j a b] at h; omega⟩) h1
      have P : 2 ^ L = 2 ^ (L - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
      have lt : q < 2 ^ (L - i) := Nat.lt_of_mul_lt_mul_right (a := 2 ^ i) (by omega)
      have := Nat.mul_le_mul_right (2 ^ i) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this
      omega
  · by_cases c : j = i
    · subst c
      rcases r2 with ⟨h, h2, h3⟩ | ⟨h, h2⟩
      · refine .inr (h ▸ ⟨by omega, by rw [dx _ (by omega), h3], fun x a' b' => ?_⟩)
        by_cases c : x = p
        · subst c; rw [dp]; omega
        · rw [dx x c]; exact pl x (by omega) b'
      · refine .inl ⟨h, fun x hx => ?_⟩
        by_cases c : x = p
        · subst c; rw [dp]; omega
        rw [dx x c]
        by_cases c' : p < x
        · exact pl x c' hx
        · have := O.order x (p - 1) (by omega) (by omega); have := O.order (p - 1) p (by omega) pk; omega
    by_cases c' : j = i - 1
    · subst c'
      rw [r1 (by omega)]
      rcases O.lasts (i - 1) a b with ⟨h, h2⟩ | ⟨h, h2, h3⟩
      · rw [if_pos h]
        refine .inr ⟨pk, by rw [dp]; omega, fun x a' b' => ?_⟩
        rw [dx x (by omega)]; exact h2 x b'
      · rw [if_neg (by omega)]
        have lt : p < r (i - 1) := Classical.byContradiction fun g => by have := O.order (r (i - 1)) p (by omega) pk; omega
        refine .inr ⟨h, by rw [dx _ (by omega), h2], fun x a' b' => ?_⟩
        rw [dx x (by omega)]; exact h3 x a' b'
    · rw [r3 j c c']
      have same : ∀ x, x ≤ k → (d' x = L - j ↔ d x = L - j) := by
        intro x hx
        by_cases g : x = p
        · subst g; rw [dp, pd]; omega
        · rw [dx x g]
      rcases O.lasts j a b with ⟨h, h2⟩ | ⟨h, h2, h3⟩
      · exact .inl ⟨h, fun x hx => fun g => h2 x hx ((same x hx).1 g)⟩
      · exact .inr ⟨h, (same _ h).2 h2, fun x a' b' => fun g => h3 x a' b' ((same x b').1 g)⟩
  · have := O.behind (.inl hc) x h h'
    by_cases c : x = p
    · subst c; omega
    · rw [dx x c]; exact this
  · have : i ≠ 1 := fun g => by subst g; simp at h; omega
    rw [dp]; omega
/-- The first symbol with a code of `L` bits gets one less. That gives one entry back. -/
theorem Owed.back (O : Owed L k d r n cost) (hs : k < none') (hc : cost < 0) (pk : p ≤ k) (pd : d p = L) (first : ∀ x, x < p → d x < L)
    (dp : d' p = L - 1) (dx : ∀ x, x ≠ p → d' x = d x) (r1 : r' 1 = p) (r2 : ∀ j, j ≠ 1 → r' j = r j) : Owed L k d' r' n (cost + 1) := by
  obtain ⟨z, zk, zl⟩ := O.less hc
  have L2 := (O.range z zk).1
  have N := need_update (L := L) (n := k + 1) (by omega : p < k + 1) dx
  have F := full_update (L := L) (n := k + 1) (by omega : p < k + 1) dx
  rw [dp, pd, Nat.sub_self, show L - (L - 1) = 1 by omega] at N
  rw [dp, pd, if_pos rfl, if_neg (by omega)] at F
  have S := O.sum; have M := O.many
  have top : ∀ x, p ≤ x → x ≤ k → d x = L := fun x a b => by have := O.order p x a b; have := (O.range x b).2; omega
  refine ⟨fun x y h h' => ?_, fun x h => ?_, by omega, by omega, fun j a b => ?_, fun h => ?_, fun _ => ⟨p, pk, by omega⟩⟩
  · by_cases a : y = p
    · subst a
      by_cases b : x = y
      · subst b; exact Nat.le_refl _
      · rw [dx x b, dp]; have := first x (by omega); omega
    · rw [dx y a]
      by_cases b : x = p
      · subst b; rw [dp, top y (by omega) h']; omega
      · rw [dx x b]; exact O.order x y h h'
  · by_cases a : x = p
    · subst a; rw [dp]; omega
    · rw [dx x a]; exact O.range x h
  · by_cases c : j = 1
    · subst c; rw [r1]
      exact .inr ⟨pk, dp, fun x a' b' => by rw [dx x (by omega), top x (by omega) b']; omega⟩
    · rw [r2 j c]
      have same : ∀ x, x ≤ k → (d' x = L - j ↔ d x = L - j) := by
        intro x hx
        by_cases g : x = p
        · subst g; rw [dp, pd]; omega
        · rw [dx x g]
      rcases O.lasts j a b with ⟨h, h2⟩ | ⟨h, h2, h3⟩
      · exact .inl ⟨h, fun x hx => fun g => h2 x hx ((same x hx).1 g)⟩
      · exact .inr ⟨h, (same _ h).2 h2, fun x a' b' => fun g => h3 x a' b' ((same x b').1 g)⟩
  · rcases h with h | h
    · omega
    · rw [r1] at h; omega
theorem full_some {t : Nat} (h : t < full L d n) : ∃ x, x < n ∧ d x = L := by
  refine Classical.byContradiction fun g => ?_
  have : full L d n = 0 := upto_zero fun x hx => if_neg fun e => g ⟨x, hx, e⟩
  omega
/-- Where the first symbol with a code of `L` bits is: behind the last with `L - 1`, or behind `m` if none has that and `m` is the last with less than `L`. -/
theorem Owed.first (O : Owed L k d r n cost) (hs : k < none') (hc : cost < 0) (hp : r 1 ≠ none' ∧ p = r 1 + 1 ∨ p = m + 1 ∧ m ≤ k ∧ d m < L ∧ ∀ x, m < x → x ≤ k → d x = L) :
    p ≤ k ∧ d p = L ∧ ∀ x, x < p → d x < L := by
  obtain ⟨z, zk, zl⟩ := O.less hc
  have L2 := (O.range z zk).1
  have M := O.many
  obtain ⟨y, yk, yl⟩ := full_some (L := L) (d := d) (n := k + 1) (t := 0) (by omega)
  have G : ∀ q, q + 1 = p → q ≤ k → d q < L → (q < y → d p = L) → p ≤ k ∧ d p = L ∧ ∀ x, x < p → d x < L := by
    intro q e qk lt h
    have : q < y := Classical.byContradiction fun g => by have := O.order y q (by omega) qk; omega
    exact ⟨by omega, h this, fun x hx => by have := O.order x q (by omega) qk; omega⟩
  rcases hp with ⟨h, rfl⟩ | ⟨rfl, mk, h, h'⟩
  · rcases O.lasts 1 (Nat.le_refl _) (by omega) with ⟨g, _⟩ | ⟨g, g2, g3⟩
    · exact absurd g h
    · exact G _ rfl g (by omega) fun lt => by
        have a := O.order (r 1) (r 1 + 1) (by omega) (by omega); have b := (O.range (r 1 + 1) (by omega)).2; have c := g3 (r 1 + 1) (by omega) (by omega); omega
  · exact G _ rfl mk h fun lt => h' _ (by omega) (by omega)
/-- When nothing is owed, the lengths fill the table, and the longest has `L` bits. -/
theorem Owed.paid (O : Owed L k d r n 0) : need L d (k + 1) = 2 ^ L ∧ ∃ x, x ≤ k ∧ d x = L := by
  have S := O.sum; have e : ((2 ^ L : Nat) : Int) = 2 ^ L := by simp
  obtain ⟨x, a, b⟩ := full_some (L := L) (d := d) (n := k + 1) (t := 0) (by have := O.many; omega)
  exact ⟨by omega, x, by omega, b⟩
end Zstd.Written
