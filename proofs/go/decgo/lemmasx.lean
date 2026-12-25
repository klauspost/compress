import decgo.lemmas
import Bridge.ExeFacts
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace decgo
open Zstd.Exe Zstd.Seq

/-! Slices as lists. -/
theorem nb_some {s : Slice UInt8} {k : Nat} (h : k < s.data.size) : (nb s)[k]? = some (s.data[k]!).toNat := by simp [nb, h]
theorem nb_eq {a b : Slice UInt8} {p q n : Nat} (ha : p + n ≤ a.data.size) (hb : q + n ≤ b.data.size) (h : ∀ k, k < n → a.data[p + k]! = b.data[q + k]!) :
    ((nb a).drop p).take n = ((nb b).drop q).take n := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < n
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop, nb_some (by omega), nb_some (by omega), h k hk]
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
theorem slice_ext {a b : Slice UInt8} (h : a.data.size = b.data.size) (g : ∀ k, k < a.data.size → a.data[k]! = b.data[k]!) : a = b := by
  have e : a.data = b.data := Array.ext h fun k h1 h2 => by have := g k h1; simpa [h1, h2] using this
  cases a; cases b; simp only at e; subst e; rfl
theorem lits32 : Int64.toInt 32 = 32 ∧ Int64.toInt 0 = 0 := by decide

variable {s : sequenceDecs} {seqs : Slice seqVals} {hist b c d e o x lits lits' : Slice UInt8} {n t w pos lpos : Int64}
theorem start_of (h : (b.data.size : Int) ≤ c.data.size) (hc : c.data.size = e.data.size) (g : ∀ k, k < e.data.size → c.data[k]! = if k < b.data.size then b.data[k]! else e.data[k]!) : start b c := by
  show c.data.toList.take b.data.size = b.data.toList
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < b.data.size
  · have := g k (by omega); rw [ite_eq_left hk] at this
    rw [List.getElem?_take_of_lt hk]
    simpa [hk, show k < c.data.size by omega] using this
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]
/-- When `s.out` grows, only its capacity changes. -/
theorem grown (h1 : c.data.size = o.data.size + b.data.size) (h2 : ∀ k : Nat, c.data[k]! = if k < o.data.size then o.data[k]! else b.data[k - o.data.size]!) (h3 : (b.data.size : Int) = n.toInt)
    (h4 : (d.data.size : Int) = (c.len - n).toInt - Int64.toInt 0) (h5 : ∀ k : Nat, k < d.data.size → d.data[k]! = c.data[(Int64.toInt 0).toNat + k]!)
    (hn : n.toInt < 2305843009213693952) (ho : (o.data.size : Int) < 1152921504606846976) : d = o := by
  have z := lits32.2
  have cl := len_int c
  rw [sub_ok (a := c.len) (b := n) (by omega)] at h4
  refine slice_ext (by omega) fun k hk => ?_
  rw [h5 k hk, z, show (0 : Int).toNat + k = k by omega, h2, ite_eq_left (by omega)]
theorem shrink {k : Int} (h1 : c.data.size = o.data.size + b.data.size) (h3 : (b.data.size : Int) = k) (e : n.toInt = k) (hn : k < 2305843009213693952) (ho : (o.data.size : Int) < 1152921504606846976) :
    Int64.toInt 0 ≤ (c.len - n).toInt ∧ (c.len - n).toInt ≤ c.data.size := by
  have z := lits32.2; have cl := len_int c
  rw [sub_ok (a := c.len) (b := n) (by omega)]; omega
theorem start_take (h : start b c) : (nb c).take b.data.size = nb b := by
  have h : c.data.toList.take b.data.size = b.data.toList := h
  simp only [nb, ← List.map_take, h]
theorem inside_ok (h : able seqs lits) (g : sized seqs lits n) (hx : (x.data.size : Int) = o.data.size + n.toInt) : inside seqs o.len x := by
  have g : n.toInt = size _ + (lits.data.size - _ : Nat) := g
  show (o.len).toInt + (size _ : Int) ≤ x.data.size; rw [len_int]; omega
theorem slack_ok (h : able seqs lits) (g : sized seqs lits n) (ht : t.toInt + n.toInt + 32 ≤ w.toInt) : slack seqs t w := by
  have g : n.toInt = size _ + (lits.data.size - _ : Nat) := g
  show t.toInt + (size _ : Int) + 32 ≤ w.toInt; omega
theorem slack_len (h : able seqs lits) (g : sized seqs lits n) (hx : (x.data.size : Int) = o.data.size + n.toInt) (hb : (x.data.size : Int) < 4611686018427387904) (hc : ¬ w.toInt < (x.len + 32).toInt) :
    slack seqs o.len w := by
  have xl := len_int x; have l := lits32.1
  rw [add_ok (by omega)] at hc
  exact slack_ok h g (by rw [len_int]; omega)
theorem nothing_of (hs : start o x) (h : fails seqs x hist lits o.len w) : nothing seqs o hist lits w := by
  have h : exec _ _ _ (by8 (nb hist) ++ by8 ((nb x).take (o.len).toInt.toNat)) = none := h
  rw [len_int, Int.toNat_natCast, start_take hs] at h
  show exec _ _ _ (by8 (nb hist) ++ by8 ((nb o).take o.data.size)) = none
  rw [List.take_of_length_le (by rw [nb_len]; exact Nat.le_refl _)]; exact h
theorem runs_sizes (h : runs seqs x hist lits b o.len w pos lpos) (hx : (x.data.size : Int) = o.data.size + n.toInt) (hn : 0 ≤ n.toInt) (hb : (b.data.size : Int) = x.data.size)
    (a : able seqs lits) (g : sized seqs lits n) (hp : 0 ≤ pos.toInt) (hl : 0 ≤ lpos.toInt) : pos.toInt ≤ b.data.size ∧ lpos.toInt ≤ lits.data.size ∧ (b.data.size : Int) - pos.toInt = lits.data.size - lpos.toInt := by
  have g : n.toInt = size _ + (lits.data.size - _ : Nat) := g
  have := Runs.sizes h (by rw [List.length_map, Array.length_toList, len_int]; omega)
  simp only [List.length_map, Array.length_toList, len_int] at this
  omega
theorem whole_of (h : runs seqs x hist lits b o.len w pos lpos) (hs : start o x) (hx : (x.data.size : Int) = o.data.size + n.toInt) (hn : 0 ≤ n.toInt) (hb : (b.data.size : Int) = x.data.size)
    (a : able seqs lits) (g : sized seqs lits n) (hp : 0 ≤ pos.toInt) (hl : 0 ≤ lpos.toInt)
    (l1 : (lits'.data.size : Int) = lits.data.size - lpos.toInt) (l2 : ∀ k : Nat, k < lits'.data.size → lits'.data[k]! = lits.data[lpos.toInt.toNat + k]!)
    (c1 : (c.data.size : Int) = b.data.size - pos.toInt) (d2 : ∀ k : Nat, k < c.data.size → d.data[k]! = if k < lits'.data.size then lits'.data[k]! else c.data[k]!)
    (e1 : e.data.size = b.data.size) (e2 : ∀ k : Nat, e.data[k]! = if pos.toInt.toNat ≤ k ∧ k < (b.data.size : Int).toNat then d.data[k - pos.toInt.toNat]! else b.data[k]!) :
    whole seqs o hist lits e lits' w := by
  obtain ⟨s1, s2, s3⟩ := runs_sizes h hx hn hb a g hp hl
  have L : nb lits' = (nb lits).drop lpos.toInt.toNat := by
    have := nb_eq (a := lits') (b := lits) (p := 0) (q := lpos.toInt.toNat) (n := lits'.data.size) (by omega) (by omega) fun k hk => by rw [Nat.zero_add]; exact l2 k hk
    rwa [List.drop_zero, List.take_of_length_le (by rw [nb_len]; exact Nat.le_refl _), List.take_of_length_le (by rw [List.length_drop, nb_len]; omega)] at this
  have A := nb_eq (a := e) (b := b) (p := 0) (q := 0) (n := pos.toInt.toNat) (by omega) (by omega) fun k hk => by rw [Nat.zero_add, e2, ite_eq_right (by omega)]
  have B := nb_eq (a := e) (b := lits) (p := pos.toInt.toNat) (q := lpos.toInt.toNat) (n := lits'.data.size) (by omega) (by omega) fun k hk => by
    rw [e2, ite_eq_left (by omega), Nat.add_sub_cancel_left, d2 k (by omega), ite_eq_left hk, l2 k hk]
  rw [List.drop_zero, List.drop_zero] at A
  rw [List.take_of_length_le (by rw [List.length_drop, nb_len]; omega), List.take_of_length_le (by rw [List.length_drop, nb_len]; omega)] at B
  have := Runs.whole (out0 := nb o) (out2 := nb e) h (by rw [len_int, Int.toNat_natCast]; exact start_take hs) A B
  show Whole _ _ _ _ _ _ (nb lits')
  rw [L]; exact this

/-- The sums do not overflow. -/
theorem sums (h1 : 0 ≤ s.seqSize.toInt) (h2 : s.seqSize.toInt < 1099511627776) (h3 : (s.out.data.size : Int) < 1152921504606846976) (h4 : (s.literals.data.size : Int) < 1099511627776) :
    (s.seqSize + s.out.len + 32).toInt = s.seqSize.toInt + s.out.data.size + 32 ∧ (s.out.len + s.seqSize).toInt = s.out.data.size + s.seqSize.toInt ∧
    (s.out.len + (s.seqSize + s.out.len + 32)).toInt = s.out.data.size + (s.seqSize.toInt + s.out.data.size + 32) ∧ (s.literals.len + 32).toInt = s.literals.data.size + 32 ∧
    Int64.toInt 32 = 32 ∧ Int64.toInt 0 = 0 := by
  have ol := len_int s.out; have ll := len_int s.literals; have l := lits32
  have g0 : (s.seqSize + s.out.len).toInt = s.seqSize.toInt + s.out.data.size := by rw [add_ok] <;> omega
  have g1 : (s.seqSize + s.out.len + 32).toInt = s.seqSize.toInt + s.out.data.size + 32 := by rw [add_ok] <;> omega
  exact ⟨g1, by rw [add_ok] <;> omega, by rw [add_ok] <;> omega, by rw [add_ok] <;> omega, l⟩
theorem extend.correct : extend.spec := by
  intro b n c
  vcgen [extend]
  all_goals go_zeta
  all_goals z_ptr
  all_goals simp only [Go2Lean.natCast_eq_cast] at *
  · omega
  · omega
  · exact start_of (by omega) (by with_reducible assumption) (by with_reducible assumption)
go_spec extend.correct
/-- What `decode` leaves, if it returns no error, is what `executeSimple` needs. -/
theorem executes {t : sequenceDecs} (g : good s) (h : done' s t seqs) : able seqs t.literals ∧ sized seqs t.literals t.seqSize := by
  obtain ⟨⟨x, e, -, -, z, -⟩, l, -⟩ := h
  have a := (g.1.size_le e).2; have b := (g.1.small e).2
  rw [able, sized, l]
  exact ⟨⟨fun q hq => ⟨(b q hq).2.2.2.1, (b q hq).2.2.2.2, (b q hq).2.2.1⟩, by omega⟩, z.trans (by show (Zstd.Dec.made _ + x.lits : Int) = Zstd.Dec.made _ + _; omega)⟩
end decgo
