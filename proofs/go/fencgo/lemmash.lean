import fencgo.lemmast
import encgo.close
import Bridge.NumInt
import Bridge.WrittenShare
/-! What `normalizeCount` needs: the steps of `Bridge/WrittenShare.lean` in Go's numbers. -/
open Go2Lean Bridge Zstd.Written Zstd.Fse
namespace fencgo
/-- Go's `1 << tableLog`, `total >> tableLog` and `(total * 3) >> (tableLog + 1)`. -/
local macro "size(" d:term ")" : term => `((if ($d).actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat ($d).actualTableLog.toNat else 0))
local macro "low(" d:term "," a:term ")" : term => `((if ($d).actualTableLog.toNat < 32 then (conv $a : UInt32) >>> UInt32.ofNat ($d).actualTableLog.toNat else 0))
local macro "one(" d:term "," a:term ")" : term => `((if (($d).actualTableLog + 1).toNat < 32 then ((conv $a : UInt32) * 3) >>> UInt32.ofNat (($d).actualTableLog + 1).toNat else 0))
/-- Go's `1 << vStepLog`, `mid`, `rStep`, and `t >> vStepLog` as a number of 32 bits. -/
local macro "wide(" d:term ")" : term => `((if (62 - (conv ($d).actualTableLog : UInt64)).toNat < 64 then (1 : UInt64) <<< UInt64.ofNat (62 - (conv ($d).actualTableLog : UInt64)).toNat else 0))
local macro "mid(" d:term ")" : term => `(((if (62 - (conv ($d).actualTableLog : UInt64) - 1).toNat < 64 then (1 : UInt64) <<< UInt64.ofNat (62 - (conv ($d).actualTableLog : UInt64) - 1).toNat else 0) - 1))
local macro "step(" d:term "," l:term "," t:term ")" : term => `(((wide($d) * (conv $l : UInt64) + mid($d)) / (conv $t : UInt64)))
local macro "part(" d:term "," t:term ")" : term => `((conv (if (62 - (conv ($d).actualTableLog : UInt64)).toNat < 64 then $t >>> UInt64.ofNat (62 - (conv ($d).actualTableLog : UInt64)).toNat else 0) : UInt32))
/-- In `normalizeCount`: `lowThreshold`, and the share of a symbol that counts `c`, before it is rounded. -/
local macro "least(" d:term "," a:term ")" : term => `((conv (if ($d).actualTableLog.toNat < 64 then ($a : Int64) >>> Int64.ofNat ($d).actualTableLog.toNat else if ($a : Int64) < 0 then -1 else 0) : UInt32))
local macro "share(" d:term "," a:term "," c:term ")" : term => `((conv (if (62 - (conv ($d).actualTableLog : UInt64)).toNat < 64 then ((conv $c : UInt64) * ((4611686018427387904 : UInt64) / (conv ($a : Int64) : UInt64))) >>> UInt64.ofNat (62 - (conv ($d).actualTableLog : UInt64)).toNat else 0) : Int16))
/-- The count of a symbol, its probability, and the number of values. -/
abbrev ct (d : Scratch) (j : Nat) : Nat := (d.count.data[j]!).toNat
abbrev probAt (d : Scratch) (j : Nat) : Int := (d.norm.data[j]!).toInt
abbrev vals (d : Scratch) : Nat := d.br.b.data.size - d.br.off.toInt.toNat
variable {d e v : Scratch} {a i : Int64} {x : Slice UInt32} {ns : Slice Int16} {dist tot one left : UInt32}
/-! ### Numbers -/
theorem conv_count {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 4294967296) : (conv x : UInt32).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem shr32n (x : UInt32) (n : Nat) (h : n < 32) : (x >>> UInt32.ofNat n).toNat = x.toNat / 2 ^ n := by
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
theorem sub32 {a b : UInt32} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 h)
theorem next32 (h : dist.toNat ≤ 65536) : (dist + 1).toNat = dist.toNat + 1 := by rw [UInt32.toNat_add]; show (_ + 1) % 2 ^ 32 = _; omega
theorem tally.nums (h : tally d) : d.norm.data.size = 256 ∧ d.count.data.size = 256 ∧ 2 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ 12 ∧ (d.actualTableLog.toNat = 5 ∨ d.actualTableLog.toNat = 6) ∧
    1 ≤ vals d ∧ vals d ≤ 65536 ∧ 0 ≤ d.br.off.toInt ∧ d.br.off.toInt ≤ d.br.b.data.size ∧ upto (ct d) d.symbolLen.toNat = vals d := by
  obtain ⟨a, b, c, e, f, g, h1, h2, -, i, j, ij, jn, -, cj⟩ := h
  have s := upto_single (f := ct d) jn
  have s' : 1 ≤ ct d j := Nat.one_le_iff_ne_zero.2 cj
  have h2 : upto (ct d) d.symbolLen.toNat = vals d := h2
  exact ⟨a, b, by omega, c, e, by omega, h1, f, g, h2⟩
theorem tally.to (h : tally d) (u : uncounted d e) : tally e := by
  obtain ⟨a, b, c, f, g⟩ := u
  unfold tally at *; rw [a, b, c, f, g]; exact h
theorem count_size (h : tally d) (u : uncounted d e) : (e.count.data.size : Int) = 256 := by have := (h.to u).nums; omega
theorem len_small (h : tally d) (u : uncounted d e) : (e.symbolLen.toNat : Int) ≤ 256 := by have := (h.to u).nums; omega
theorem uncounted.refl : uncounted d d := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem uncounted.norm (u : uncounted d v) (h : ns.data.size = v.norm.data.size) : uncounted d { v with norm := ns } := ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, h.trans u.2.2.2.2⟩
theorem remain_nat (h : tally d) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) : a.toInt = (vals d : Int) ∧ (conv a : UInt32).toNat = vals d := by
  obtain ⟨-, -, -, -, -, b1, b2, b3, b4, -⟩ := h.nums
  have : a.toInt = (vals d : Int) := by unfold vals; omega
  exact ⟨this, by rw [conv_count (by omega) (by omega), this]; rfl⟩
theorem size_nat (h : tally d) : size(d).toNat = 2 ^ d.actualTableLog.toNat ∧ 32 ≤ 2 ^ d.actualTableLog.toNat ∧ 2 ^ d.actualTableLog.toNat ≤ 64 := by
  rcases h.nums.2.2.2.2.1 with e | e <;> rw [e] <;> decide
theorem low_nat (h : tally d) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) : low(d, a).toNat = vals d / 2 ^ d.actualTableLog.toNat := by
  have l := h.nums.2.2.2.2.1
  rw [ite_eq_left (by omega), shr32n _ _ (by omega), (remain_nat h ha).2]
theorem one_nat (h : tally d) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) : one(d, a).toNat = vals d * 3 / 2 ^ (d.actualTableLog.toNat + 1) := by
  have l := h.nums.2.2.2.2.1
  have b := h.nums.2.2.2.2.2.2.1
  have e : (d.actualTableLog + 1).toNat = d.actualTableLog.toNat + 1 := by rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
  rw [e, ite_eq_left (by omega), shr32n _ _ (by omega), UInt32.toNat_mul, (remain_nat h ha).2, show (3 : UInt32).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
/-! ### Loops over the counts -/
theorem ended (h : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) : i.toInt.toNat = x.data.size := by
  rw [Int64.lt_iff_toInt_lt] at h; omega
theorem count_at (u : uncounted d e) (u' : uncounted d v) (hn : (x.data.size : Int) = (e.symbolLen.toNat : Int)) (ht : tells e.count x) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) :
    (x.data[i.toInt.toNat]!).toNat = ct v i.toInt.toNat ∧ i.toInt.toNat < v.symbolLen.toNat ∧ (i + 1).toInt.toNat = i.toInt.toNat + 1 := by
  have n := next_lt h
  rw [Int64.lt_iff_toInt_lt] at h
  have q : i.toInt.toNat < x.data.size := by omega
  refine ⟨by rw [ht _ q, u.2.2.1, ← u'.2.2.1], by rw [u'.1, ← u.1]; omega, by omega⟩
/-- The index is inside the probabilities. -/
theorem at_norm (t : tally d) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (e.symbolLen.toNat : Int)) (ht : tells e.count x) (u : uncounted d e) (u' : uncounted d v) : i.toInt < (v.norm.data.size : Int) := by
  have := (count_at u u' hn ht h h0 h2).2.1
  have := (t.to u').nums
  omega
/-! ### The first loop: rare symbols get a cell -/
theorem rare_start (h : tally d) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) : rare d 0 0 (conv a) one := by
  show Rare (vals d) _ _ _ 0 0 (conv a : UInt32).toNat
  rw [(remain_nat h ha).2]; exact Rare.start
/-- What `half` says when some symbol waits. -/
theorem half.nums (t : tally d) (u : uncounted d e) (h : half e dist tot) : dist.toNat ≤ e.symbolLen.toNat ∧ e.symbolLen.toNat ≤ 12 ∧ tot.toNat ≤ 65536 ∧
    (size(d) - dist).toNat = 2 ^ d.actualTableLog.toNat - dist.toNat ∧ 20 ≤ (size(d) - dist).toNat ∧ (size(d) - dist).toNat ≤ 64 ∧ dist.toNat ≤ 2 ^ d.actualTableLog.toNat := by
  have n := (t.to u).nums
  have z := size_nat t
  have f := Half.few h
  have w := waits_had (f := ct e) (p := probAt e) e.symbolLen.toNat
  have c : tot.toNat = upto (waits (ct e) (probAt e)) e.symbolLen.toNat := Half.count h
  have s := sub32 (a := size(d)) (b := dist) (by omega)
  refine ⟨f, by omega, by omega, by omega, by omega, by omega, by omega⟩
theorem half_of (t : tally d) (u : uncounted d e) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt)
    (h3 : ¬ i < x.len) (r : rare e i dist tot one(d, a)) : half e dist tot ∧ 0 < tot.toNat := by
  have n := (t.to u).nums
  have en : i.toInt.toNat = e.symbolLen.toNat := by rw [ended h3 h1 h2, u.1]; omega
  have r : Rare (vals e) one(d, a).toNat (ct e) (probAt e) i.toInt.toNat dist.toNat tot.toNat := r
  have o := one_nat t ha
  have ve : vals d = vals e := by unfold vals; rw [u.2.2.2.1]
  rw [en] at r
  exact ⟨r.half n.2.2.2.2.2.2.2.2.2, r.some (L := d.actualTableLog.toNat) (by omega) (by omega) (by have := t.nums; omega) (by rw [o, ve])⟩
/-- A symbol of the first loop. -/
theorem rare_step (t : tally d) (u : uncounted d v) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (r : rare v i dist tot one) {p : Int16} (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then p else v.norm.data[k]!) {dist' tot' : UInt32}
    (hp : p = 0 ∧ x.data[i.toInt.toNat]! = 0 ∧ dist' = dist ∧ tot' = tot ∨ (p = -1 ∨ p = 1) ∧ ¬ x.data[i.toInt.toNat]! = 0 ∧ x.data[i.toInt.toNat]! ≤ one ∧ dist' = dist + 1 ∧ tot' = tot - x.data[i.toInt.toNat]! ∨
      p = -2 ∧ ¬ x.data[i.toInt.toNat]! = 0 ∧ dist' = dist ∧ tot' = tot) : rare { v with norm := ns } (i + 1) dist' tot' one := by
  obtain ⟨c, l, nx⟩ := count_at uncounted.refl u hn ht h h0 h2
  have n := (t.to u).nums
  have r : Rare (vals v) one.toNat (ct v) (probAt v) i.toInt.toNat dist.toNat tot.toNat := r
  have sm : upto (ct v) i.toInt.toNat + ct v i.toInt.toNat ≤ vals v := by
    have mono : ∀ {m n : Nat}, m ≤ n → upto (ct v) m ≤ upto (ct v) n := fun {m n} h => by
      induction h with
      | refl => exact Nat.le_refl _
      | step _ ih => rw [upto]; omega
    have := mono (show i.toInt.toNat + 1 ≤ v.symbolLen.toNat by omega)
    rw [upto] at this; omega
  have few : dist.toNat ≤ 12 := by
    have := upto_le (n := i.toInt.toNat) (f := fun j => cells (probAt v j)) (m := 1) fun j hj => by have := r.each j hj; show cells (probAt v j) ≤ 1; unfold cells; split <;> omega
    have := r.cells; omega
  have w := waits_had (f := ct v) (p := probAt v) i.toInt.toNat
  have hc := r.count
  have zero : x.data[i.toInt.toNat]! = 0 ↔ ct v i.toInt.toNat = 0 := by rw [← c]; exact UInt32.toNat_inj.symm
  show Rare (vals v) one.toNat (ct v) (fun j => (ns.data[j]!).toInt) (i + 1).toInt.toNat dist'.toNat tot'.toNat
  rw [nx]
  have here : (ns.data[i.toInt.toNat]!).toInt = p.toInt := by rw [g, ite_eq_left rfl]
  refine r.step (fun j hj => by show (ns.data[j]!).toInt = _; rw [g, ite_eq_right hj]) sm ?_
  simp only [here]
  rcases hp with ⟨rfl, q, rfl, rfl⟩ | ⟨p1, q, o, rfl, rfl⟩ | ⟨rfl, q, rfl, rfl⟩
  · exact Or.inl ⟨rfl, zero.1 q, rfl, rfl⟩
  · have o := UInt32.le_iff_toNat_le.1 o
    refine Or.inr (Or.inl ⟨by rcases p1 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, mt zero.2 q, by omega, next32 (by omega), ?_⟩)
    rw [sub32 (by omega), c]
  · exact Or.inr (Or.inr ⟨rfl, mt zero.2 q, rfl, rfl⟩)
theorem rare_none (t : tally d) (u : uncounted d v) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (r : rare v i dist tot one) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 0 else v.norm.data[k]!) (z : x.data[i.toInt.toNat]! = 0) : rare { v with norm := ns } (i + 1) dist tot one :=
  rare_step t u hn ht h h0 h2 r g (Or.inl ⟨rfl, z, rfl, rfl⟩)
theorem rare_low (t : tally d) (u : uncounted d v) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (r : rare v i dist tot one(d, a)) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then -1 else v.norm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (o : x.data[i.toInt.toNat]! ≤ low(d, a)) :
    rare { v with norm := ns } (i + 1) (dist + 1) (tot - x.data[i.toInt.toNat]!) one(d, a) := by
  refine rare_step t u hn ht h h0 h2 r g (Or.inr (Or.inl ⟨Or.inl rfl, z, ?_, rfl, rfl⟩))
  have o := UInt32.le_iff_toNat_le.1 o
  rw [low_nat t ha] at o
  refine UInt32.le_iff_toNat_le.2 (Nat.le_trans o ?_)
  rw [one_nat t ha]
  rcases t.nums.2.2.2.2.1 with e | e <;> rw [e] <;> simp only [Nat.reducePow, Nat.reduceAdd] <;> omega
theorem rare_one (t : tally d) (u : uncounted d v) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (r : rare v i dist tot one) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 1 else v.norm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (o : x.data[i.toInt.toNat]! ≤ one) :
    rare { v with norm := ns } (i + 1) (dist + 1) (tot - x.data[i.toInt.toNat]!) one := rare_step t u hn ht h h0 h2 r g (Or.inr (Or.inl ⟨Or.inr rfl, z, o, rfl, rfl⟩))
theorem rare_wait (t : tally d) (u : uncounted d v) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (r : rare v i dist tot one) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then -2 else v.norm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) : rare { v with norm := ns } (i + 1) dist tot one :=
  rare_step t u hn ht h h0 h2 r g (Or.inr (Or.inr ⟨rfl, z, rfl, rfl⟩))
/-! ### The second loop: more symbols get a single cell -/
theorem left_ne (h : 20 ≤ left.toNat ∧ left.toNat ≤ 64) : ¬ left = 0 ∧ ¬ left * 2 = 0 ∧ (left * 2).toNat = left.toNat * 2 := by
  have e : (left * 2).toNat = left.toNat * 2 := by rw [UInt32.toNat_mul]; show _ * 2 % 2 ^ 32 = _; omega
  refine ⟨fun q => ?_, fun q => ?_, e⟩
  · rw [q] at h; exact absurd h.1 (by decide)
  · rw [q] at e; change 0 = _ at e; omega
theorem left_ne1 (t : tally d) (h : half e dist tot) (u : uncounted d e) : ¬ size(d) - dist = 0 := by have n := half.nums t u h; exact (left_ne ⟨n.2.2.2.2.1, n.2.2.2.2.2.1⟩).1
theorem left_ne2 (t : tally d) (h : half e dist tot) (u : uncounted d e) : ¬ (size(d) - dist) * 2 = 0 := by have n := half.nums t u h; exact (left_ne ⟨n.2.2.2.2.1, n.2.2.2.2.2.1⟩).2.1
theorem enough_start (t : tally d) (h : half e dist tot) (h0 : 0 < tot.toNat) (u : uncounted d e) : enough tot (tot * 3 / ((size(d) - dist) * 2)) (size(d) - dist) 0 := by
  have n := half.nums t u h
  have l : 20 ≤ (size(d) - dist).toNat ∧ (size(d) - dist).toNat ≤ 64 := ⟨n.2.2.2.2.1, n.2.2.2.2.2.1⟩
  refine ⟨tot.toNat, h0, n.2.2.1, ?_, Nat.le_add_right _ _, l.1, l.2⟩
  rw [UInt32.toNat_div, (left_ne l).2.2, UInt32.toNat_mul, show (3 : UInt32).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
theorem next_index (h : i < x.len) (h0 : 0 ≤ i.toInt) : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by have := next_lt h; omega
theorem enough_skip (g : enough tot one left i) (h : i < x.len) (h0 : 0 ≤ i.toInt) : enough tot one left (i + 1) := by
  obtain ⟨t, a, b, c, f, g⟩ := g
  exact ⟨t, a, b, c, by rw [next_index h h0, Nat.succ_mul]; omega, g⟩
/-- After the second loop, some symbol still waits. -/
theorem enough.some (t : tally d) (h : enough tot one left i) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (e.symbolLen.toNat : Int)) (u : uncounted d e) : 0 < tot.toNat := by
  obtain ⟨t', a, b, k, f, g, g'⟩ := h
  have n := (t.to u).nums
  rw [ended h3 h1 h2] at f
  have o : one.toNat ≤ t' * 3 / 40 := by rw [k]; exact Nat.div_le_div_left (by omega) (by decide)
  have := Nat.mul_le_mul (show x.data.size ≤ 12 by omega) o
  omega
theorem half_take (t : tally d) (u : uncounted d v) (c : (x.data[i.toInt.toNat]!).toNat = ct v i.toInt.toNat) (l : i.toInt.toNat < v.symbolLen.toNat) (h : half v dist tot) (hp : v.norm.data[i.toInt.toNat]! = -2)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 1 else v.norm.data[k]!) : half { v with norm := ns } (dist + 1) (tot - x.data[i.toInt.toNat]!) ∧ (x.data[i.toInt.toNat]!).toNat ≤ tot.toNat := by
  have nn := half.nums t u h
  have h : Half v.symbolLen.toNat (ct v) (probAt v) dist.toNat tot.toNat := h
  have s := h.single (i := i.toInt.toNat) (q := fun j => (ns.data[j]!).toInt) l (by show (v.norm.data[i.toInt.toNat]!).toInt = -2; rw [hp]; rfl)
    (fun j hj => by show (ns.data[j]!).toInt = _; rw [g, ite_eq_right hj]) (by show (ns.data[i.toInt.toNat]!).toInt = 1; rw [g, ite_eq_left rfl]; rfl)
  have le : (x.data[i.toInt.toNat]!).toNat ≤ tot.toNat := by rw [c]; exact s.2
  refine ⟨?_, le⟩
  show Half v.symbolLen.toNat (ct v) (fun j => (ns.data[j]!).toInt) (dist + 1).toNat (tot - x.data[i.toInt.toNat]!).toNat
  rw [next32 (by omega), sub32 le, c]; exact s.1
/-- `half_take`, from what the loop knows. -/
theorem half_next (t : tally d) (k : half v dist tot) (hp : v.norm.data[i.toInt.toNat]! = -2) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 1 else v.norm.data[k]!) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt)
    (hn : (x.data.size : Int) = (e.symbolLen.toNat : Int)) (ht : tells e.count x) (u : uncounted d e) (u' : uncounted d v) : half { v with norm := ns } (dist + 1) (tot - x.data[i.toInt.toNat]!) := by
  obtain ⟨c, l, -⟩ := count_at u u' hn ht h h0 h2
  exact (half_take t u' c l k hp g).1
theorem enough_take (t : tally d) (q : enough tot one left i) (o : x.data[i.toInt.toNat]! ≤ one) (k : half v dist tot) (hp : v.norm.data[i.toInt.toNat]! = -2) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 1 else v.norm.data[k]!)
    (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (e.symbolLen.toNat : Int)) (ht : tells e.count x) (u : uncounted d e) (u' : uncounted d v) : enough (tot - x.data[i.toInt.toNat]!) one left (i + 1) := by
  obtain ⟨c, l, n⟩ := count_at u u' hn ht h h0 h2
  have l := (half_take t u' c l k hp g).2
  obtain ⟨t, a, b, k, f, g⟩ := q
  have o := UInt32.le_iff_toNat_le.1 o
  exact ⟨t, a, b, k, by rw [n, Nat.succ_mul, sub32 l]; omega, g⟩
/-- Not every symbol has a single cell, whatever `distributed == symbolLen + 1` was meant to find. -/
theorem poor (t : tally d) (h : half e (conv e.symbolLen + 1) tot) (u : uncounted d e) : False := by
  have n := half.nums t u h
  have c : (conv e.symbolLen : UInt32).toNat = e.symbolLen.toNat := by
    have := e.symbolLen.toNat_lt; show (UInt32.ofInt (e.symbolLen.toNat : Int)).toNat = _; simp [UInt32.ofInt]; omega
  have : ((conv e.symbolLen : UInt32) + 1).toNat = e.symbolLen.toNat + 1 := by rw [next32 (by omega), c]
  omega
/-! ### The last loop: the others share what is left -/
theorem conv64_32 (x : UInt64) : (conv x : UInt32).toNat = x.toNat % 4294967296 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
theorem log_is (t : tally d) : d.actualTableLog = 5 ∨ d.actualTableLog = 6 := by
  rcases t.nums.2.2.2.2.1 with e | e
  · exact Or.inl (UInt8.toNat_inj.1 e)
  · exact Or.inr (UInt8.toNat_inj.1 e)
theorem mid_nat (t : tally d) : mid(d).toNat = 2 ^ (62 - d.actualTableLog.toNat - 1) - 1 ∧ wide(d).toNat = 2 ^ (62 - d.actualTableLog.toNat) := by
  rcases log_is t with e | e <;> rw [e] <;> decide +kernel
theorem step_nat (t : tally d) (l : left.toNat ≤ 2 ^ d.actualTableLog.toNat) : step(d, left, tot).toNat = (2 ^ (62 - d.actualTableLog.toNat) * left.toNat + mid(d).toNat) / tot.toNat := by
  obtain ⟨m, w⟩ := mid_nat t
  rw [UInt64.toNat_div, conv32_64, UInt64.toNat_add, UInt64.toNat_mul, conv32_64, w, m]
  congr 1
  rcases t.nums.2.2.2.2.1 with e | e <;> rw [e] at l ⊢ <;> simp only [Nat.reducePow, Nat.reduceSub] at * <;> omega
/-- The numbers of the last loop. -/
theorem scale_of (t : tally d) (u : uncounted d e) (h : half e dist tot) (h0 : 0 < tot.toNat) :
    (mid(d).toNat + step(d, size(d) - dist, tot).toNat * tot.toNat) / 2 ^ (62 - d.actualTableLog.toNat) = 2 ^ d.actualTableLog.toNat - dist.toNat ∧
      mid(d).toNat + step(d, size(d) - dist, tot).toNat * tot.toNat < 2 ^ 63 ∧ mid(d).toNat < 2 ^ (62 - d.actualTableLog.toNat) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := half.nums t u h
  obtain ⟨m, w⟩ := mid_nat t
  have st := step_nat (left := size(d) - dist) (tot := tot) t (by omega)
  rw [n4] at st
  have b : tot.toNat ≤ mid(d).toNat := by rw [m]; rcases t.nums.2.2.2.2.1 with e | e <;> rw [e] <;> simp only [Nat.reducePow, Nat.reduceSub] <;> omega
  obtain ⟨p, q, r⟩ := scale h0 m (by have := t.nums; omega) st b
  refine ⟨p, Nat.lt_of_le_of_lt q ?_, r⟩
  rw [m]
  rcases t.nums.2.2.2.2.1 with e | e <;> rw [e] <;> simp only [Nat.reducePow, Nat.reduceSub] <;> omega
theorem rest_start (t : tally d) (u : uncounted d e) (h : half e dist tot) (h0 : 0 < tot.toNat) : rest1 e 0 dist tot mid(d) step(d, size(d) - dist, tot) mid(d) := by
  have m := (scale_of t u h h0).2.2
  show Rest _ (62 - e.actualTableLog.toNat) _ _ _ _ _ _ 0 _
  rw [u.2.1]; exact Half.rest h m
variable {m r s : UInt64}
theorem rest_skip (n : (i + 1).toInt.toNat = i.toInt.toNat + 1) (h : rest1 v i dist tot m r s) (hp : ¬ v.norm.data[i.toInt.toNat]! = -2) : rest1 v (i + 1) dist tot m r s := by
  show Rest _ _ _ _ _ _ _ _ (i + 1).toInt.toNat _
  rw [n]; exact Rest.skip h fun q => hp (Int16.toInt_inj.1 q)
/-- What `weight` is, and that nothing is cut off. -/
theorem weight_of (t : tally d) (u : uncounted d e) (h : half e dist tot) (h0 : 0 < tot.toNat) (u' : uncounted d v) (c : (x.data[i.toInt.toNat]!).toNat = ct v i.toInt.toNat) (l : i.toInt.toNat < v.symbolLen.toNat)
    (h1 : rest1 v i dist tot mid(d) step(d, size(d) - dist, tot) s) (hp : v.norm.data[i.toInt.toNat]! = -2) :
    (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot)).toNat = s.toNat + ct v i.toInt.toNat * step(d, size(d) - dist, tot).toNat ∧
      (part(d, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot))) - part(d, s)).toNat =
        (s.toNat + ct v i.toInt.toNat * step(d, size(d) - dist, tot).toNat) / 2 ^ (62 - d.actualTableLog.toNat) - s.toNat / 2 ^ (62 - d.actualTableLog.toNat) ∧
      (s.toNat + ct v i.toInt.toNat * step(d, size(d) - dist, tot).toNat) / 2 ^ (62 - d.actualTableLog.toNat) ≤ 64 := by
  obtain ⟨p, q, -⟩ := scale_of t u h h0
  have h1 : Rest v.symbolLen.toNat (62 - v.actualTableLog.toNat) dist.toNat tot.toNat mid(d).toNat step(d, size(d) - dist, tot).toNat (ct v) (probAt v) i.toInt.toNat s.toNat := h1
  rw [u'.2.1] at h1
  have most := h1.most l (by show (v.norm.data[i.toInt.toNat]!).toInt = -2; rw [hp]; rfl)
  have z := (size_nat t).2.2
  have w : (62 - (conv d.actualTableLog : UInt64)).toNat = 62 - d.actualTableLog.toNat := by rcases log_is t with e | e <;> rw [e] <;> decide +kernel
  generalize step(d, size(d) - dist, tot) = r at *
  have e : (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * r).toNat = s.toNat + ct v i.toInt.toNat * r.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, conv32_64, c, Nat.mod_eq_of_lt (a := ct v i.toInt.toNat * r.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
  have big := Nat.div_le_div_right (c := 2 ^ (62 - d.actualTableLog.toNat)) most
  have low := Nat.div_le_div_right (c := 2 ^ (62 - d.actualTableLog.toNat)) (Nat.le_add_right s.toNat (ct v i.toInt.toNat * r.toNat))
  rw [p] at big
  have sh : ∀ y : UInt64, y.toNat / 2 ^ (62 - d.actualTableLog.toNat) ≤ 64 → part(d, y).toNat = y.toNat / 2 ^ (62 - d.actualTableLog.toNat) := fun y hy => by
    rw [w, ite_eq_left (by omega), conv64_32, shr _ _ (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨e, ?_, by omega⟩
  have s1 := sh (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * r) (by rw [e]; omega)
  have s2 := sh s (by omega)
  rw [e] at s1
  rw [sub32 (by rw [s1, s2]; exact low), s1, s2]
theorem rest_give (t : tally d) (u : uncounted d e) (h : half e dist tot) (h0 : 0 < tot.toNat) (u' : uncounted d v) (c : (x.data[i.toInt.toNat]!).toNat = ct v i.toInt.toNat) (l : i.toInt.toNat < v.symbolLen.toNat) (n : (i + 1).toInt.toNat = i.toInt.toNat + 1)
    (h1 : rest1 v i dist tot mid(d) step(d, size(d) - dist, tot) s) (hp : v.norm.data[i.toInt.toNat]! = -2) (w : ¬ part(d, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot))) - part(d, s) < 1)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then (conv (part(d, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot))) - part(d, s)) : Int16) else v.norm.data[k]!) :
    rest1 { v with norm := ns } (i + 1) dist tot mid(d) step(d, size(d) - dist, tot) (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot)) := by
  obtain ⟨a1, a2, a3⟩ := weight_of t u h h0 u' c l h1 hp
  have h1 : Rest v.symbolLen.toNat (62 - v.actualTableLog.toNat) dist.toNat tot.toNat mid(d).toNat step(d, size(d) - dist, tot).toNat (ct v) (probAt v) i.toInt.toNat s.toNat := h1
  have w : 1 ≤ (part(d, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot))) - part(d, s)).toNat := Nat.le_of_not_lt fun q => w (UInt32.lt_iff_toNat_lt.2 q)
  rw [a2] at w
  show Rest v.symbolLen.toNat (62 - v.actualTableLog.toNat) dist.toNat tot.toNat mid(d).toNat step(d, size(d) - dist, tot).toNat (ct v) (fun j => (ns.data[j]!).toInt) (i + 1).toInt.toNat _
  rw [n, a1]
  rw [u'.2.1] at h1 ⊢
  refine h1.give l (by show (v.norm.data[i.toInt.toNat]!).toInt = -2; rw [hp]; rfl) (fun j hj => by show (ns.data[j]!).toInt = _; rw [g, ite_eq_right hj]) ?_ w
  show (ns.data[i.toInt.toNat]!).toInt = _
  rw [g, ite_eq_left rfl, conv32_16i (by rw [a2]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)), a2]
theorem rest_end (t : tally d) (hr : rest1 v i dist tot mid(d) step(d, size(d) - dist, tot) s) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (e.symbolLen.toNat : Int))
    (h : half e dist tot) (h0 : 0 < tot.toNat) (u : uncounted d e) (u' : uncounted d v) : shared v := by
  have hr : Rest v.symbolLen.toNat (62 - v.actualTableLog.toNat) dist.toNat tot.toNat mid(d).toNat step(d, size(d) - dist, tot).toNat (ct v) (probAt v) i.toInt.toNat s.toNat := hr
  have en : i.toInt.toNat = v.symbolLen.toNat := by rw [ended h3 h1 h2, u'.1, ← u.1]; omega
  rw [en, u'.2.1] at hr
  show Shared v.actualTableLog.toNat v.symbolLen.toNat (ct v) (probAt v)
  rw [u'.2.1]
  exact hr.done (scale_of t u h h0).1 (half.nums t u h).2.2.2.2.2.2
theorem skip_next (r1 : rest1 v i dist tot m r s) (hp : ¬ v.norm.data[i.toInt.toNat]! = -2) (h : i < x.len) (h0 : 0 ≤ i.toInt) : rest1 v (i + 1) dist tot m r s := rest_skip (next_index h h0) r1 hp
theorem give_next (t : tally d) (r1 : rest1 v i dist tot mid(d) step(d, size(d) - dist, tot) s) (hp : v.norm.data[i.toInt.toNat]! = -2) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (e.symbolLen.toNat : Int))
    (ht : tells e.count x) (k : half e dist tot) (k0 : 0 < tot.toNat) (u : uncounted d e) (u' : uncounted d v) (w : ¬ part(d, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot))) - part(d, s) < 1)
    (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then (conv (part(d, (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot))) - part(d, s)) : Int16) else v.norm.data[k]!) :
    rest1 { v with norm := ns } (i + 1) dist tot mid(d) step(d, size(d) - dist, tot) (s + (conv (x.data[i.toInt.toNat]!) : UInt64) * step(d, size(d) - dist, tot)) := by
  obtain ⟨c, l, n⟩ := count_at u u' hn ht h h0 h2
  exact rest_give t u k k0 u' c l n r1 hp w g
theorem conv_ne (h : 0 < tot.toNat) : ¬ (conv tot : UInt64) = 0 := fun q => by have := conv32_64 tot; rw [q] at this; change 0 = _ at this; omega
theorem no_total (h : 0 < (0 : UInt32).toNat) : False := absurd h (by decide)
/-! ### `normalizeCount`: each its share, rounded -/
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
theorem least_nat (t : tally d) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) : least(d, a).toNat = vals d / 2 ^ d.actualTableLog.toNat := by
  have r := (remain_nat t ha).1
  have n := t.nums
  have q : (a >>> Int64.ofNat d.actualTableLog.toNat).toInt = ((vals d / 2 ^ d.actualTableLog.toNat : Nat) : Int) := by
    rw [shr64i _ (by rcases n.2.2.2.2.1 with e | e <;> rw [e] <;> decide), r]; simp
  have le := Nat.div_le_self (vals d) (2 ^ d.actualTableLog.toNat)
  generalize vals d / 2 ^ d.actualTableLog.toNat = y at *
  rw [ite_eq_left (by omega), conv_count (by omega) (by omega), q]; rfl
theorem remain_ne (t : tally d) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) : ¬ (conv a : UInt64) = 0 := fun q => by
  have r := (remain_nat t ha).1
  have n := t.nums
  have := conv_count64 (x := a) (by omega)
  rw [q, r] at this; change 0 = _ at this; omega
/-- A share is a cell at least, and no more than all. -/
theorem share_nums {c : UInt32} (t : tally d) {a' : Int64} (h : ¬ c ≤ least(d, a')) (ha' : a'.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) (hc : c.toNat ≤ vals d) : ∀ a : Int64, a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt →
    1 ≤ share(d, a, c).toInt ∧ share(d, a, c).toInt ≤ 64 := by
  intro a ha
  have n := t.nums
  have r := (remain_nat t ha).1
  have h : vals d / 2 ^ d.actualTableLog.toNat < c.toNat := by rw [← least_nat t ha']; exact Nat.lt_of_not_le fun q => h (UInt32.le_iff_toNat_le.2 q)
  obtain ⟨s1, s2, s3⟩ := share n.2.2.2.2.2.1 (Nat.le_trans n.2.2.2.2.2.2.1 (by decide)) n.2.2.2.2.1 h hc
  have w : (62 - (conv d.actualTableLog : UInt64)).toNat = 62 - d.actualTableLog.toNat := by rcases log_is t with e | e <;> rw [e] <;> decide +kernel
  have m : ((conv c : UInt64) * ((4611686018427387904 : UInt64) / (conv a : UInt64))).toNat = c.toNat * (2 ^ 62 / vals d) := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, conv32_64, conv_count64 (by omega), r, show (4611686018427387904 : UInt64).toNat = 2 ^ 62 from rfl, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt s1 (by decide))
  have z := (size_nat t).2.2
  have v : (((conv c : UInt64) * ((4611686018427387904 : UInt64) / (conv a : UInt64))) >>> UInt64.ofNat (62 - d.actualTableLog.toNat)).toNat = c.toNat * (2 ^ 62 / vals d) / 2 ^ (62 - d.actualTableLog.toNat) := by rw [shr _ _ (by omega), m]
  rw [w, ite_eq_left (by omega), conv64_16i (by omega), v]
  omega
/-- The index of `rtbTable`. -/
theorem share_index {c : UInt32} (S : ∀ a : Int64, a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt → 1 ≤ share(d, a, c).toInt ∧ share(d, a, c).toInt ≤ 64) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) (l : share(d, a, c) < 8) : (0 : Int) ≤ (conv share(d, a, c) : Int64).toInt ∧ (conv share(d, a, c) : Int64).toInt < (rtbTable.data.size : Int) := by
  have h := S a ha
  rw [conv16i_i, rtbTable.size_eq]
  have := Int16.lt_iff_toInt_lt.1 l
  change _ < (8 : Int) at this
  omega
theorem share_up {q : Int16} (h : 1 ≤ q.toInt ∧ q.toInt ≤ 64) : (1 ≤ q.toInt ∧ q.toInt ≤ 65) ∧ 1 ≤ (q + 1).toInt ∧ (q + 1).toInt ≤ 65 := by
  have o : (1 : Int16).toInt = 1 := rfl
  rw [add16 (by omega) (by omega)]; omega
theorem count_le (u : uncounted d v) (t : tally d) (h : i.toInt.toNat < v.symbolLen.toNat) : ct v i.toInt.toNat ≤ vals d := by
  have n := (t.to u).nums
  have s := upto_single (f := ct v) h
  have ve : vals v = vals d := by unfold vals; rw [u.2.2.2.1]
  omega
variable {st p lp : Int16} {big : Int64}
theorem first_start (t : tally d) : first1 d 0 (if d.actualTableLog.toNat < 16 then (1 : Int16) <<< Int16.ofNat d.actualTableLog.toNat else 0) 0 0 := by
  refine ⟨?_, by decide⟩
  have e : (if d.actualTableLog.toNat < 16 then (1 : Int16) <<< Int16.ofNat d.actualTableLog.toNat else 0).toInt = ((2 ^ d.actualTableLog.toNat : Nat) : Int) := by
    rcases t.nums.2.2.2.2.1 with e | e <;> rw [e] <;> decide
  rw [e]; exact First.start
/-- The numbers of `First` stay small. -/
theorem first_nums (t : tally d) (u : uncounted d v) (r : first1 v i st big lp) (h : i.toInt.toNat ≤ v.symbolLen.toNat) : -800 ≤ st.toInt ∧ st.toInt ≤ 64 ∧ 0 ≤ lp.toInt ∧ lp.toInt ≤ 65 := by
  have n := (t.to u).nums
  have z := (size_nat (t.to u)).2
  have a := First.near r.1
  have b := First.pos r.1
  omega
theorem at_first (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (u : uncounted d v) :
    (x.data[i.toInt.toNat]!).toNat = ct v i.toInt.toNat ∧ i.toInt.toNat < v.symbolLen.toNat ∧ (i + 1).toInt.toNat = i.toInt.toNat + 1 := count_at uncounted.refl u hn ht h h0 h2
theorem put_other (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then p else v.norm.data[k]!) : (∀ j, j ≠ i.toInt.toNat → (ns.data[j]!).toInt = probAt v j) ∧ (ns.data[i.toInt.toNat]!).toInt = p.toInt :=
  ⟨fun j hj => by rw [g, ite_eq_right hj], by rw [g, ite_eq_left rfl]⟩
theorem first_none (r : first1 v i st big lp) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then 0 else v.norm.data[k]!) (z : x.data[i.toInt.toNat]! = 0) (h : i < x.len) (h0 : 0 ≤ i.toInt) (h2 : (x.data.size : Int) = x.len.toInt)
    (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (u : uncounted d v) : first1 { v with norm := ns } (i + 1) st big lp := by
  obtain ⟨c, l, nx⟩ := at_first h h0 h2 hn ht u
  obtain ⟨g1, g2⟩ := put_other g
  refine ⟨?_, r.2⟩
  show First _ _ _ _ (i + 1).toInt.toNat _ _ _
  rw [nx]; exact r.1.none g1 g2 (by show ct v _ = 0; rw [← c, z]; rfl)
theorem first_low (t : tally d) (r : first1 v i st big lp) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then -1 else v.norm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (o : x.data[i.toInt.toNat]! ≤ least(d, a)) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (u : uncounted d v) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) : first1 { v with norm := ns } (i + 1) (st - 1) big lp := by
  obtain ⟨c, l, nx⟩ := at_first h h0 h2 hn ht u
  obtain ⟨g1, g2⟩ := put_other g
  have n := first_nums t u r (by omega)
  have ve : vals v = vals d := by unfold vals; rw [u.2.2.2.1]
  have o := UInt32.le_iff_toNat_le.1 o
  rw [least_nat t ha, c] at o
  have one : (1 : Int16).toInt = 1 := rfl
  refine ⟨?_, r.2⟩
  show First _ (vals v) _ _ (i + 1).toInt.toNat _ _ _
  rw [nx, sub16 (by omega) (by omega)]
  exact r.1.low g1 g2 (fun q => z (UInt32.toNat_inj.1 (c.trans q))) (by show ct v _ ≤ vals v / _; rw [ve, u.2.1]; exact o)
theorem first_high (t : tally d) (r : first1 v i st big lp) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then p else v.norm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (hp : 1 ≤ p.toInt ∧ p.toInt ≤ 65) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (u : uncounted d v) :
    (lp < p → first1 { v with norm := ns } (i + 1) (st - p) i p) ∧ (¬ lp < p → first1 { v with norm := ns } (i + 1) (st - p) big lp) := by
  obtain ⟨c, l, nx⟩ := at_first h h0 h2 hn ht u
  obtain ⟨g1, g2⟩ := put_other g
  have n := first_nums t u r (by omega)
  have s : (st - p).toInt = st.toInt - p.toInt := sub16 (by omega) (by omega)
  have q : ct v i.toInt.toNat ≠ 0 := fun q => z (UInt32.toNat_inj.1 (c.trans q))
  refine ⟨fun w => ⟨?_, h0⟩, fun w => ⟨?_, r.2⟩⟩ <;> (show First _ _ _ _ (i + 1).toInt.toNat _ _ _; rw [nx, s])
  · exact r.1.high g1 g2 q hp.1 hp.2 (Or.inr ⟨rfl, rfl⟩)
  · exact r.1.high g1 g2 q hp.1 hp.2 (Or.inl ⟨rfl, rfl, mt Int16.lt_iff_toInt_lt.2 w⟩)
/-- A share that is not rounded up. -/
theorem first_share {c : UInt32} (t : tally d) (S : ∀ a : Int64, a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt → 1 ≤ share(d, a, c).toInt ∧ share(d, a, c).toInt ≤ 64) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) (r : first1 v i st big lp) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then share(d, a, c) else v.norm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (u : uncounted d v) :
    (lp < share(d, a, c) → first1 { v with norm := ns } (i + 1) (st - (share(d, a, c))) i (share(d, a, c))) ∧ (¬ lp < share(d, a, c) → first1 { v with norm := ns } (i + 1) (st - (share(d, a, c))) big lp) := first_high t r g z (share_up (S a ha)).1 h h0 h2 hn ht u
/-- A share that is. -/
theorem first_up {c : UInt32} (t : tally d) (S : ∀ a : Int64, a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt → 1 ≤ share(d, a, c).toInt ∧ share(d, a, c).toInt ≤ 64) (ha : a.toInt = (d.br.b.data.size : Int) - d.br.off.toInt) (r : first1 v i st big lp) (g : ∀ k : Nat, ns.data[k]! = if k = i.toInt.toNat then share(d, a, c) + 1 else v.norm.data[k]!) (z : ¬ x.data[i.toInt.toNat]! = 0) (h : i < x.len) (h0 : 0 ≤ i.toInt)
    (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (ht : tells d.count x) (u : uncounted d v) :
    (lp < share(d, a, c) + 1 → first1 { v with norm := ns } (i + 1) (st - (share(d, a, c) + 1)) i (share(d, a, c) + 1)) ∧ (¬ lp < share(d, a, c) + 1 → first1 { v with norm := ns } (i + 1) (st - (share(d, a, c) + 1)) big lp) := first_high t r g z (share_up (S a ha)).2 h h0 h2 hn ht u
/-- The symbol with the most. -/
theorem first_most (t : tally d) (r : first1 v i st big lp) (h3 : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (u : uncounted d v) :
    0 ≤ big.toInt ∧ big.toInt < (v.norm.data.size : Int) ∧ 0 < lp.toInt ∧ (v.norm.data[big.toInt.toNat]!).toInt = lp.toInt := by
  have n := (t.to u).nums
  have en : i.toInt.toNat = v.symbolLen.toNat := by rw [ended h3 h1 h2, u.1]; omega
  have r1 : First v.actualTableLog.toNat (vals v) (ct v) (probAt v) i.toInt.toNat st.toInt big.toInt.toNat lp.toInt := r.1
  rw [en] at r1
  obtain ⟨a, b, c⟩ := r1.some n.2.2.2.2.2.2.2.2.2 (by omega) (by omega) (by omega)
  have := r.2
  exact ⟨this, by omega, a, c⟩
theorem first_end (t : tally d) (r : first1 v i st big lp) (g : ∀ k : Nat, ns.data[k]! = if k = big.toInt.toNat then v.norm.data[big.toInt.toNat]! + st else v.norm.data[k]!) (q : ¬ v.norm.data[big.toInt.toNat]! >>> 1 ≤ -st) (h3 : ¬ i < x.len)
    (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = (d.symbolLen.toNat : Int)) (u : uncounted d v) : shared { v with norm := ns } := by
  have n := (t.to u).nums
  have en : i.toInt.toNat = v.symbolLen.toNat := by rw [ended h3 h1 h2, u.1]; omega
  obtain ⟨-, -, m1, m2⟩ := first_most t r h3 h1 h2 hn u
  have k := first_nums t u r (by omega)
  obtain ⟨g1, g2⟩ := put_other g
  have r1 : First v.actualTableLog.toNat (vals v) (ct v) (probAt v) i.toInt.toNat st.toInt big.toInt.toNat lp.toInt := r.1
  rw [en] at r1
  have ng : (-st).toInt = -st.toInt := by rw [Int16.toInt_neg, Int.bmod_eq_of_le] <;> omega
  have q := Int.lt_of_not_ge fun x => q (Int16.le_iff_toInt_le.2 x)
  rw [half16, m2, ng] at q
  exact r1.done n.2.2.2.2.2.2.2.2.2 (by omega) (by omega) (by omega) q g1 (by rw [g2, add16 (by omega) (by omega), m2])
theorem uncounted.trans (h : uncounted d e) (k : uncounted e v) : uncounted d v := ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.trans h.2.2.2.2⟩
theorem len_sub {b : Slice UInt8} {o : Int64} (h0 : 0 ≤ o.toInt) (h : o.toInt ≤ (b.data.size : Int)) : (b.len - o).toInt = (b.data.size : Int) - o.toInt := by
  have := b.size_lt
  rw [Int64.toInt_sub, Slice.toInt_len, Slice.size_eq, Int.bmod_eq_of_le] <;> omega
open encgo in
/-- What is known where paths meet: some symbol waits. -/
macro "s_facts" : tactic => `(tactic| (
  (try (have S := half_of t! t! t! t! t! t! t! t!; z_ands))
  (try have S := enough.some t! t! t! t! t! t! t!)
  (try (exfalso; first | exact no_total t! | exact poor t! t! t!))))
open encgo in
/-- The lemmas about the loops of `normalizeCount2`, each for the conditions of its form. -/
macro "s_loops" : tactic => `(tactic| first
  | with_reducible contradiction
  | with_reducible exact uncounted.refl
  | with_reducible exact uncounted.norm t! t!
  | with_reducible exact count_size t! t!
  | with_reducible exact len_small t! t!
  | with_reducible exact up_low t! t!
  | with_reducible exact up_high t! t!
  | with_reducible exact up_less t! t!
  | with_reducible exact at_norm t! t! t! t! t! t! t! t!
  | with_reducible exact at_norm t! t! t! t! t! t! uncounted.refl t!
  | with_reducible exact rare_start t! t!
  | with_reducible exact rare_none t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact rare_low t! t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact rare_one t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact rare_wait t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact left_ne1 t! t! t!
  | with_reducible exact left_ne2 t! t! t!
  | with_reducible exact conv_ne t!
  | with_reducible exact enough_start t! t! t! t!
  | with_reducible exact enough_skip t! t! t!
  | with_reducible exact enough_take t! t! t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact half_next t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact rest_start t! t! t! t!
  | with_reducible exact skip_next t! t! t! t!
  | with_reducible exact give_next t! t! t! t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact rest_end t! t! t! t! t! t! t! t! t! t!)
open encgo in
/-- The share of the symbol that the loop of `normalizeCount` is at. -/
macro "s_share" : tactic => `(tactic| (
  have C := at_first t! t! t! t! t! t!
  have S := share_nums t! t! t! (by rw [C.1]; exact count_le t! t! C.2.1)))
open encgo in
/-- The lemmas about the loop of `normalizeCount`, each for the conditions of its form. -/
macro "s_first" : tactic => `(tactic| first
  | with_reducible exact remain_ne t! t!
  | with_reducible exact first_start t!
  | with_reducible exact first_none t! t! t! t! t! t! t! t! t!
  | with_reducible exact first_low t! t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact (share_index t! t! t!).1
  | with_reducible exact (share_index t! t! t!).2
  | with_reducible exact (first_share t! t! t! t! t! t! t! t! t! t! t! t!).1 t!
  | with_reducible exact (first_share t! t! t! t! t! t! t! t! t! t! t! t!).2 t!
  | with_reducible exact (first_up t! t! t! t! t! t! t! t! t! t! t! t!).1 t!
  | with_reducible exact (first_up t! t! t! t! t! t! t! t! t! t! t! t!).2 t!
  | with_reducible exact (first_most t! t! t! t! t! t! t!).1
  | with_reducible exact (first_most t! t! t! t! t! t! t!).2.1
  | with_reducible exact first_end t! t! t! t! t! t! t! t! t!
  | with_reducible exact tally.to t! t!
  | with_reducible exact uncounted.trans t! t!)
open encgo in
macro "s_nums" : tactic => `(tactic| (
  z_get fencgo.tally ht
  z_add (fencgo.tally.to ht)
  z_add @fencgo.tally.nums
  z_ands
  c_num))
end fencgo
