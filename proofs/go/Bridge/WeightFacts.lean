import Bridge.WeightSpec
/-! Why the table that huff0's `ReadTable` makes from the weights is a Huffman table with entries for whole codes. -/
namespace Zstd.Huff
theorem acc_mono {R : Nat → Nat} {m n : Nat} (h : m ≤ n) : acc R m ≤ acc R n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)
theorem acc_congr {R Q : Nat → Nat} {n : Nat} (h : ∀ r, 1 ≤ r → r ≤ n → R r = Q r) : acc R n = acc Q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [acc, acc, ih fun r a b => h r a (by omega), h (n + 1) (by omega) (Nat.le_refl _)]
/-- The entries for the higher weights are a multiple of `2^m`. -/
theorem acc_rest {R : Nat → Nat} {m n : Nat} (h : m ≤ n) : ∃ k, acc R n = acc R m + k * 2 ^ m := by
  induction h with
  | refl => exact ⟨0, by omega⟩
  | @step n h ih =>
    obtain ⟨k, e⟩ := ih
    refine ⟨k + R (n + 1) * 2 ^ (n - m), ?_⟩
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel h]
    change acc R n + R (n + 1) * 2 ^ n = _
    omega
/-- So each weight's entries start at a multiple of their number, if all of them fill the table. -/
theorem acc_dvd {R : Nat → Nat} {L m : Nat} (t : acc R L = 2 ^ L) (h : m ≤ L) : ∃ k, acc R m = k * 2 ^ m := by
  obtain ⟨k, e⟩ := acc_rest (R := R) h
  refine ⟨2 ^ (L - m) - k, ?_⟩
  rw [Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel h]; omega
/-- After some symbols, `c r` of them with weight `r`: the entries of each are in the table, behind those of the others with its weight.
`P m j v`: `v` is right for the symbol that has `j` others with its weight, `m + 1`, before it. -/
def Blocks (L : Nat) (R c : Nat → Nat) (P : Nat → Nat → Nat → Prop) (e : Nat → Nat) : Prop :=
  ∀ m, m < L → ∀ j, j < c (m + 1) → ∃ v, P m j v ∧ v % 256 = L - m ∧ v < 65536 ∧ ∀ t, t < 2 ^ m → e (acc R m + j * 2 ^ m + t) = v
/-- One more symbol, with weight `m + 1`. -/
theorem Blocks.add {L : Nat} {R c c' : Nat → Nat} {P : Nat → Nat → Nat → Prop} {e e' : Nat → Nat} {m v : Nat} (b : Blocks L R c P e) (hm : m < L) (hc : ∀ r, c r ≤ R r) (h' : ∀ r, c' r = if r = m + 1 then c r + 1 else c r) (hr : c (m + 1) < R (m + 1))
    (hp : P m (c (m + 1)) v) (hv : v % 256 = L - m) (hv' : v < 65536) (he : ∀ x, e' x = if acc R m + c (m + 1) * 2 ^ m ≤ x ∧ x < acc R m + c (m + 1) * 2 ^ m + 2 ^ m then v else e x) : Blocks L R c' P e' := by
  intro k hk j hj
  by_cases a : k = m ∧ j = c (m + 1)
  · obtain ⟨rfl, rfl⟩ := a
    exact ⟨v, hp, hv, hv', fun t ht => by rw [he, ite_eq_left (by omega)]⟩
  have hj' : j < c (k + 1) := by
    rw [h'] at hj; split at hj
    · rename_i q; have : k = m := by omega
      subst this; omega
    · exact hj
  obtain ⟨w, w0, w1, w2, w3⟩ := b k hk j hj'
  refine ⟨w, w0, w1, w2, fun t ht => ?_⟩
  rw [he, ite_eq_right ?_]; exact w3 t ht
  rintro ⟨x1, x2⟩
  have hR := hc (k + 1)
  have e1 : (j + 1) * 2 ^ k ≤ R (k + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  have e2 : (c (m + 1) + 1) * 2 ^ m ≤ R (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at e1 e2
  rcases Nat.lt_trichotomy k m with l | l | l
  · have := acc_mono (R := R) (show k + 1 ≤ m from l); rw [acc] at this; omega
  · subst l
    have : j < c (k + 1) := hj'
    have : (j + 1) * 2 ^ k ≤ c (k + 1) * 2 ^ k := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · have := acc_mono (R := R) (show m + 1 ≤ k from l); rw [acc] at this; omega
/-- Where an entry is. -/
theorem find_block {R : Nat → Nat} {n x : Nat} (h : x < acc R n) : ∃ m, m < n ∧ acc R m ≤ x ∧ x < acc R m + R (m + 1) * 2 ^ m := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero x)
  | succ n ih =>
    by_cases a : x < acc R n
    · obtain ⟨m, h1, h2⟩ := ih a; exact ⟨m, by omega, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, by omega, h⟩
/-- **The table is one that the decoders can use.** -/
theorem Blocks.table {L : Nat} {R e : Nat → Nat} {P : Nat → Nat → Nat → Prop} (hL : 1 ≤ L ∧ L ≤ 11) (t : acc R L = 2 ^ L) (b : Blocks L R R P e) : (⟨L, e⟩ : Table).Valid ∧ (⟨L, e⟩ : Table).Prefix := by
  have block : ∀ x, x < 2 ^ L → ∃ m v, m < L ∧ v % 256 = L - m ∧ v < 65536 ∧ ∀ y, y / 2 ^ m = x / 2 ^ m → e y = v := by
    intro x hx
    obtain ⟨m, hm, h1, h2⟩ := find_block (t ▸ hx)
    obtain ⟨k, hk⟩ := acc_dvd t (Nat.le_of_lt hm)
    have p : 0 < 2 ^ m := Nat.two_pow_pos m
    obtain ⟨v, -, v1, v2, v3⟩ := b m hm ((x - acc R m) / 2 ^ m) ((Nat.div_lt_iff_lt_mul p).2 (by omega))
    refine ⟨m, v, hm, v1, v2, fun y hy => ?_⟩
    have q : x / 2 ^ m = k + (x - acc R m) / 2 ^ m := by
      have : x = (x - acc R m) + k * 2 ^ m := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul_div_right _ _ p]; omega
    have d := Nat.div_add_mod y (2 ^ m)
    rw [hy, q, Nat.mul_add, Nat.mul_comm _ k, ← hk, Nat.mul_comm] at d
    rw [← d]; exact v3 _ (Nat.mod_lt _ p)
  refine ⟨⟨hL, fun x hx => ?_⟩, fun x y hx hy h => ?_⟩
  · obtain ⟨m, v, hm, v1, v2, v3⟩ := block x hx
    dsimp only at hx ⊢
    rw [v3 x rfl]; omega
  · obtain ⟨m, v, hm, v1, v2, v3⟩ := block x hx
    dsimp only at h ⊢
    rw [v3 x rfl, v1, show L - (L - m) = m by omega] at h
    rw [v3 x rfl, v3 y h.symm]

/-! ### Counting the weights -/
theorem cnt_append {a b : List Nat} {r : Nat} : cnt (a ++ b) r = cnt a r + cnt b r := List.count_append
theorem cnt_one {x r : Nat} : cnt [x] r = if r = x then 1 else 0 := by
  by_cases h : r = x
  · subst h; simp
  · have h' : ¬ x = r := fun e => h e.symm
    simp [h, h']
theorem cnt_le {a : List Nat} {r : Nat} : cnt a r ≤ a.length := List.count_le_length
/-- Weight `lw` once more. -/
theorem acc_one {R Q : Nat → Nat} {lw n : Nat} (h : ∀ r, Q r = R r + if r = lw then 1 else 0) (h1 : 1 ≤ lw) (hn : lw ≤ n) : acc Q n = acc R n + 2 ^ (lw - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [acc, acc, h]
    by_cases a : lw = n + 1
    · subst a
      rw [acc_congr (Q := R) (n := n) (fun r _ _ => by rw [h, ite_eq_right (by omega)]; rfl), ite_eq_left rfl, Nat.add_mul, Nat.add_sub_cancel]; omega
    · rw [ih (by omega), ite_eq_right (by omega), Nat.add_zero]; omega
theorem acc_zero {R : Nat → Nat} {m n : Nat} (h : m ≤ n) (z : ∀ r, m < r → r ≤ n → R r = 0) : acc R n = acc R m := by
  induction h with
  | refl => rfl
  | @step n h ih => rw [acc, ih fun r a b => z r a (by omega), z (n + 1) (Nat.lt_succ_of_le h) (Nat.le_refl _)]; omega
theorem acc_ge {R : Nat → Nat} {r n : Nat} (h1 : 1 < r) (hn : r ≤ n) : R 1 + R r * 2 ^ (r - 1) ≤ acc R n := by
  have a := acc_mono (R := R) (show 1 ≤ r - 1 by omega)
  have b := acc_mono (R := R) hn
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [acc] at b
  have : acc R 1 = R 1 := by simp [acc]
  rw [Nat.add_sub_cancel] at *; omega
theorem acc_lt {R : Nat → Nat} {b n : Nat} (h : ∀ r, R r ≤ b) : acc R n ≤ b * 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := Nat.mul_le_mul_right (2 ^ n) (h (n + 1))
    rw [acc, Nat.pow_succ]; have e : b * (2 ^ n * 2) = b * 2 ^ n * 2 := by rw [Nat.mul_assoc]
    omega
/-- Four histograms `h` and the bits `seen` have the weights `p`. No bit of `seen` is above those of the weights. -/
def Tallied (p : List Nat) (h : Nat → Nat → Nat) (seen : Nat) : Prop := (∀ r, r < 16 → h 0 r + h 1 r + h 2 r + h 3 r = cnt (p.map (· % 16)) r) ∧ (∀ v ∈ p, v ≤ seen) ∧ ((∀ v ∈ p, v < 16) → seen < 16)
/-- The last weight fills the table up to a power of 2. -/
theorem whole_of {ws : List Nat} {T L lw : Nat} (ht : T = acc (cnt ws) 15) (z : ∀ r, 11 < r → r ≤ 15 → cnt ws r = 0) (le : ∀ w ∈ ws, w ≤ 15) (h0 : T ≠ 0) (hL : L = T.log2 + 1) (h11 : L ≤ 11)
    (hr : lw = (2 ^ L - T).log2 + 1) (hp : 2 ^ (2 ^ L - T).log2 = 2 ^ L - T) (two : 2 ≤ cnt (ws ++ [lw]) 1) : Whole L (ws ++ [lw]) ∧ lw ≤ L := by
  obtain ⟨l1, l2⟩ := (Nat.log2_eq_iff h0).1 rfl
  rw [← hL] at l2
  have p : 2 ^ L = 2 ^ T.log2 * 2 := by rw [hL, Nat.pow_succ]
  have hlw : lw ≤ L := by
    have := (Nat.log2_lt (n := 2 ^ L - T) (k := L) (by omega)).2 (by have := Nat.two_pow_pos L; omega)
    omega
  have e : acc (cnt (ws ++ [lw])) 11 = 2 ^ L := by
    rw [acc_one (R := cnt ws) (lw := lw) (fun r => by rw [cnt_append, cnt_one]) (by omega) (by omega), ← acc_zero (R := cnt ws) (show 11 ≤ 15 by omega) z, ← ht, hr, Nat.add_sub_cancel, hp]; omega
  have hi : ∀ r, L < r → r ≤ 11 → cnt (ws ++ [lw]) r = 0 := by
    intro r h1 h2
    have g := acc_ge (R := cnt (ws ++ [lw])) (r := r) (n := 11) (by omega) h2
    rcases Nat.eq_zero_or_pos (cnt (ws ++ [lw]) r) with h | h
    · exact h
    · have : 2 ^ L ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul_right (2 ^ (r - 1)) h
      omega
  refine ⟨⟨⟨by omega, h11⟩, by rw [← e]; exact (acc_zero h11 hi).symm, fun w hw => ?_⟩, hlw⟩
  have c : 0 < cnt (ws ++ [lw]) w := List.count_pos_iff.2 hw
  rcases Nat.lt_or_ge L w with h | h
  · exfalso
    rcases Nat.lt_or_ge 11 w with h' | h'
    · rcases List.mem_append.1 hw with q | q
      · have := z w h' (le w q); have : 0 < cnt ws w := List.count_pos_iff.2 q; omega
      · have := List.mem_singleton.1 q; omega
    · have := hi w h h'; omega
  · exact h
/-- The start of each rank: `r` has them for the weights below `n`, and the counts for the others. -/
structure Ranked (L : Nat) (ws r : List Nat) (n next : Nat) : Prop where
  all : Whole L ws
  size : r.length = 16
  next : next = acc (cnt ws) (n - 1)
  ranks : ∀ m, m < L → r.getD (m + 1) 0 = if m + 1 < n then acc (cnt ws) m else cnt ws (m + 1)
/-- `v` is the entry of the symbol with weight `m + 1` that has `j` others with that weight before it. -/
def EntryOf (L : Nat) (ws : List Nat) (m j v : Nat) : Prop := ∃ n, n < ws.length ∧ ws.getD n 0 = m + 1 ∧ cnt (ws.take n) (m + 1) = j ∧ v = L - m + 256 * n
/-- The entries of the first `n` symbols are in the table. -/
structure Laid (L : Nat) (ws r e : List Nat) (n : Nat) : Prop where
  all : Whole L ws
  size : r.length = 16 ∧ e.length = 2048
  ranks : ∀ m, m < L → r.getD (m + 1) 0 = acc (cnt ws) m + cnt (ws.take n) (m + 1) * 2 ^ m
  blocks : Blocks L (cnt ws) (cnt (ws.take n)) (EntryOf L ws) (fun x => e.getD x 0)
theorem Ranked.laid {L n : Nat} {ws r e : List Nat} {k : Nat} (g : Ranked L ws r n k) (hn : L < n) (he : e.length = 2048) : Laid L ws r e 0 :=
  ⟨g.all, ⟨g.size, he⟩, fun m hm => by rw [g.ranks m hm, ite_eq_left (by omega)]; simp, fun m _ j hj => by simp at hj⟩
theorem Ranked.start {L : Nat} {ws r : List Nat} (h : Whole L ws) (hs : r.length = 16) (hr : ∀ m, m < L → r.getD (m + 1) 0 = cnt ws (m + 1)) : Ranked L ws r 1 0 :=
  ⟨h, hs, rfl, fun m hm => by rw [hr m hm, ite_eq_right (by omega)]⟩
theorem cnt_take {ws : List Nat} {n r : Nat} (h : n < ws.length) : cnt (ws.take (n + 1)) r = cnt (ws.take n) r + if r = ws.getD n 0 then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, cnt_append, cnt_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem cnt_take_lt {ws : List Nat} {n : Nat} (h : n < ws.length) : cnt (ws.take n) (ws.getD n 0) < cnt ws (ws.getD n 0) := by
  have a := cnt_take (r := ws.getD n 0) h
  rw [ite_eq_left rfl] at a
  have : cnt (ws.take (n + 1)) (ws.getD n 0) ≤ cnt ws (ws.getD n 0) := (List.take_sublist ..).count_le _
  omega
/-- A symbol without a code. -/
theorem Laid.skip {L n : Nat} {ws r e : List Nat} (g : Laid L ws r e n) (h : n < ws.length) (z : ws.getD n 0 = 0) : Laid L ws r e (n + 1) := by
  have q : ∀ m, cnt (ws.take (n + 1)) (m + 1) = cnt (ws.take n) (m + 1) := fun m => by rw [cnt_take h, z, ite_eq_right (by omega)]; rfl
  exact ⟨g.all, g.size, fun m hm => by rw [q, g.ranks m hm], fun m hm j hj => g.blocks m hm j (by rw [q] at hj; exact hj)⟩
/-- Where the entries of the next symbol go, and that there is room. -/
theorem Laid.room {L n : Nat} {ws r e : List Nat} (g : Laid L ws r e n) (h : n < ws.length) (z : ws.getD n 0 ≠ 0) :
    1 ≤ ws.getD n 0 ∧ ws.getD n 0 ≤ L ∧ r.getD (ws.getD n 0) 0 + 2 ^ (ws.getD n 0 - 1) ≤ 2 ^ L := by
  have w := g.all.low (ws.getD n 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h)
  obtain ⟨m, hm⟩ : ∃ m, ws.getD n 0 = m + 1 := ⟨ws.getD n 0 - 1, by omega⟩
  have l := cnt_take_lt h
  rw [hm] at l w ⊢
  refine ⟨by omega, w, ?_⟩
  rw [g.ranks m (by omega), Nat.add_sub_cancel]
  have a := acc_mono (R := cnt ws) w
  rw [g.all.sum, acc] at a
  have b := Nat.mul_le_mul_right (2 ^ m) l
  rw [Nat.succ_mul] at b; omega
/-- One more symbol. -/
theorem Laid.step {L n v : Nat} {ws r r' e e' : List Nat} (g : Laid L ws r e n) (h : n < ws.length) (z : ws.getD n 0 ≠ 0) (hs : r'.length = r.length ∧ e'.length = e.length) (hv : v = L + 1 - ws.getD n 0 + 256 * n) (hv' : v < 65536)
    (hr : ∀ j, r'.getD j 0 = if j = ws.getD n 0 then r.getD j 0 + 2 ^ (ws.getD n 0 - 1) else r.getD j 0)
    (he : ∀ x, e'.getD x 0 = if r.getD (ws.getD n 0) 0 ≤ x ∧ x < r.getD (ws.getD n 0) 0 + 2 ^ (ws.getD n 0 - 1) then v else e.getD x 0) : Laid L ws r' e' (n + 1) := by
  obtain ⟨w1, w2, -⟩ := g.room h z
  have l := cnt_take_lt h
  have q := fun j => cnt_take (r := j) h
  obtain ⟨m, hm⟩ : ∃ m, ws.getD n 0 = m + 1 := ⟨ws.getD n 0 - 1, by omega⟩
  rw [hm] at l q hr he hv w2
  rw [Nat.add_sub_cancel] at hr he
  have lg := g.all.log
  refine ⟨g.all, ⟨hs.1.trans g.size.1, hs.2.trans g.size.2⟩, fun k hk => ?_, ?_⟩
  · rw [hr, q, g.ranks k hk]
    by_cases a : k = m
    · subst a; rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_mul]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · refine g.blocks.add (v := v) w2 (fun r => (List.take_sublist ..).count_le _) (fun r => ?_) l ⟨n, h, hm, rfl, by omega⟩ (by omega) hv' (fun x => ?_)
    · rw [q]; split <;> rfl
    · rw [he, g.ranks m (by omega)]
/-- **At the end the table is one that the decoders can use.** -/
theorem Laid.table {L n : Nat} {ws r e : List Nat} (g : Laid L ws r e n) (h : ws.length ≤ n) : (⟨L, fun x => e.getD x 0⟩ : Table).Valid ∧ (⟨L, fun x => e.getD x 0⟩ : Table).Prefix :=
  Blocks.table g.all.log g.all.sum (by have := g.blocks; rwa [List.take_of_length_le h] at this)
/-- Two symbols with the same weight have different numbers of others before them. -/
theorem cnt_inj {ws : List Nat} {a b : Nat} (ha : a < ws.length) (hb : b < ws.length) (e : ws.getD a 0 = ws.getD b 0) (h : cnt (ws.take a) (ws.getD a 0) = cnt (ws.take b) (ws.getD a 0)) : a = b := by
  have up : ∀ {x y : Nat}, x < y → x < ws.length → cnt (ws.take x) (ws.getD x 0) < cnt (ws.take y) (ws.getD x 0) := fun {x y} l hx => by
    have a := cnt_take (r := ws.getD x 0) hx
    rw [ite_eq_left rfl] at a
    have : cnt (ws.take (x + 1)) (ws.getD x 0) ≤ cnt (ws.take y) (ws.getD x 0) := (List.take_sublist_take_left l).count_le _
    omega
  rcases Nat.lt_trichotomy a b with l | l | l
  · have := up l ha; omega
  · exact l
  · have := up l hb; rw [← e] at this; omega
/-- **And it has the right symbols.** -/
theorem Laid.entries {L n : Nat} {ws r e : List Nat} (g : Laid L ws r e n) (h : ws.length ≤ n) : Entries L ws (fun x => e.getD x 0) := by
  intro k hk z t ht
  have w := g.all.low (ws.getD k 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
  have l := cnt_take_lt hk
  obtain ⟨m, hm⟩ : ∃ m, ws.getD k 0 = m + 1 := ⟨ws.getD k 0 - 1, by omega⟩
  have b := g.blocks
  rw [List.take_of_length_le h] at b
  obtain ⟨v, ⟨q, q1, q2, q3, q4⟩, -, -, v3⟩ := b m (by omega) (cnt (ws.take k) (m + 1)) (by rw [hm] at l; exact l)
  have := cnt_inj q1 hk (by rw [q2, hm]) (by rw [q2]; exact q3)
  subst this
  rw [hm, Nat.add_sub_cancel] at ht
  have := v3 t ht
  rw [first, hm, Nat.add_sub_cancel]
  rw [this, q4]; omega
end Zstd.Huff
