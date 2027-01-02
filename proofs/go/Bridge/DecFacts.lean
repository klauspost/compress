import Bridge.DecSpec
/-! Facts about `Bridge/DecSpec.lean`: sizes, and which of the functions `decode` may take. -/
namespace Zstd.Dec
open Zstd.Seq
variable {g : In} {T : Part → Nat → Cell} {N : Nat}

theorem take_lt {p n v q : Nat} (h : take N p n = some (v, q)) : v < 2 ^ n ∧ q = p - n := by
  unfold take at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩
  · cases h
theorem nums_lt {s : Part → Cell} {p q : Nat} {v : Part → Nat} (h : nums N s p = some (v, q)) (k : Part) : (s k).base ≤ v k ∧ v k < (s k).base + 2 ^ (s k).extra := by
  unfold nums at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨o, p1⟩, h1, ⟨m, p2⟩, h2, ⟨l, p3⟩, h3, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have := (take_lt h1).1; have := (take_lt h2).1; have := (take_lt h3).1
  cases k <;> dsimp only <;> omega
/-- The repeated offsets are ones that an `int` can hold. -/
def Small (r : Prev) : Prop := r.r1 < 2 ^ 63 ∧ r.r2 < 2 ^ 63 ∧ r.r3 < 2 ^ 63
theorem offset_small {v ll : Nat} {r : Prev} (hv : v < 2 ^ 63) (h : Small r) : (offset v ll r).1 < 2 ^ 63 ∧ Small (offset v ll r).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold offset
  split
  · exact ⟨by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), h1, h2⟩
  · (try dsimp only)
    generalize (if ll = 0 then v + 1 else v) = y
    split
    · exact ⟨h1, h1, h2, h3⟩
    · exact ⟨h2, h2, h1, h3⟩
    · exact ⟨h3, h3, h1, h2⟩
    · exact ⟨by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), h1, h2⟩
/-- The state is one that the decoder may come to. -/
def In.At (g : In) (x : State) : Prop := (∀ p, g.has p (x.s p)) ∧ Small x.r
theorem In.Good.start {max lits : Nat} (h : g.Good max) : g.At (g.start lits) := ⟨fun _ => .inl rfl, h.prev.1.2, h.prev.2.1.2, h.prev.2.2.2⟩
theorem one_size {max : Nat} (hg : g.Good max) {last : Bool} {x y : State} {q : Seq} (hx : g.At x) (h : one g.table N last x = some (q, y)) :
    g.At y ∧ q.ll + y.lits = x.lits ∧ q.ml < 131075 ∧ q.ll < 2 ^ 63 ∧ q.off < 2 ^ 63 ∧ 3 ≤ q.ml ∧ 1 ≤ q.off := by
  unfold one at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨v, p⟩, hn, h⟩ := h
  have v1 := nums_lt hn .ll; have v2 := nums_lt hn .ml; have v3 := nums_lt hn .off
  have n1 := (hg.cells _ _ (hx.1 .ll)).1.num; have n2 := (hg.cells _ _ (hx.1 .ml)).1.num; have n3 := (hg.cells _ _ (hx.1 .off)).1.num
  dsimp only at n1 n2 n3
  have : 2 ^ (x.s .off).extra ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) n3.1
  have sm := offset_small (v := v .off) (ll := v .ll) (by omega) hx.2
  have fin : ∀ (s : Part → Cell) (p' : Nat), (∀ r, g.has r (s r)) → (if (offset (v .off) (v .ll) x.r).1 = 0 ∨ x.lits < v .ll then none else
      some ((⟨v .ll, v .ml, (offset (v .off) (v .ll) x.r).1⟩ : Seq), (⟨p', s, (offset (v .off) (v .ll) x.r).2, x.lits - v .ll⟩ : State))) = some (q, y) →
      g.At y ∧ q.ll + y.lits = x.lits ∧ q.ml < 131075 ∧ q.ll < 2 ^ 63 ∧ q.off < 2 ^ 63 ∧ 3 ≤ q.ml ∧ 1 ≤ q.off := by
    intro s p' hs h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨hs, sm.2⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, sm.1, by dsimp only; omega, by dsimp only; omega⟩
  split at h
  · exact fin _ _ hx.1 h
  · obtain ⟨⟨s, p'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    refine fin s p' ?_ h
    unfold states at hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨l, p1⟩, h1, ⟨m, p2⟩, h2, ⟨o, p3⟩, h3, hs⟩ := hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    intro p
    cases p
    · exact .inr ⟨_, by have := (take_lt h1).1; have := (hg.cells _ _ (hx.1 .ll)).1.next; omega, rfl⟩
    · exact .inr ⟨_, by have := (take_lt h2).1; have := (hg.cells _ _ (hx.1 .ml)).1.next; omega, rfl⟩
    · exact .inr ⟨_, by have := (take_lt h3).1; have := (hg.cells _ _ (hx.1 .off)).1.next; omega, rfl⟩
theorem all_size {max : Nat} (hg : g.Good max) : ∀ n {x y : State} {l : List Seq}, g.At x → all g.table N n x = some (l, y) →
    (made l + y.lits ≤ x.lits + n * 131075 ∧ (l.map fun q => q.ll).sum + y.lits = x.lits) ∧ Small y.r ∧ ∀ q ∈ l, q.ll < 2 ^ 63 ∧ q.ml < 2 ^ 63 ∧ q.off < 2 ^ 63 ∧ 3 ≤ q.ml ∧ 1 ≤ q.off
  | 0, x, y, l, hx, h => by simp only [all, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp [made], hx.2, fun _ h => by cases h⟩
  | n + 1, x, y, l, hx, h => by
    simp only [all, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, x1⟩, h1, ⟨l1, x2⟩, h2, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a, b, c, d, e, f⟩ := one_size hg hx h1
    obtain ⟨i1, i2, i3⟩ := all_size hg n a h2
    refine ⟨by simp only [made, List.map_cons, List.sum_cons, Nat.add_mul] at i1 ⊢; omega, i2, fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨d, by omega, e, f⟩
    · exact i3 r hr

/-- Only the cells that the table log says matter. -/
theorem states_congr {max : Nat} (hg : g.Good max) (hT : ∀ p i, i < 2 ^ g.log p → T p i = g.table p i) {s : Part → Cell} (hs : ∀ p, g.has p (s p)) (p : Nat) :
    states T N s p = states g.table N s p := by
  unfold states
  cases h1 : take N p (s .ll).bits with
  | none => rfl
  | some a =>
    obtain ⟨l, p1⟩ := a; simp only [Option.bind_eq_bind, Option.bind_some]
    cases h2 : take N p1 (s .ml).bits with
    | none => rfl
    | some a =>
      obtain ⟨m, p2⟩ := a; simp only [Option.bind_some]
      cases h3 : take N p2 (s .off).bits with
      | none => rfl
      | some a =>
        obtain ⟨o, p3⟩ := a; simp only [Option.bind_some]
        rw [hT .ll _ (by have := (take_lt h1).1; have := (hg.cells _ _ (hs .ll)).1.next; omega), hT .ml _ (by have := (take_lt h2).1; have := (hg.cells _ _ (hs .ml)).1.next; omega),
          hT .off _ (by have := (take_lt h3).1; have := (hg.cells _ _ (hs .off)).1.next; omega)]
theorem all_congr {max : Nat} (hg : g.Good max) (hT : ∀ p i, i < 2 ^ g.log p → T p i = g.table p i) : ∀ n {x : State}, g.At x → all T N n x = all g.table N n x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    have e : one T N (n == 0) x = one g.table N (n == 0) x := by
      unfold one
      cases nums N x.s x.p with
      | none => rfl
      | some a => simp only [Option.bind_eq_bind, Option.bind_some, states_congr hg hT hx.1]
    simp only [all, e]
    cases h : one g.table N (n == 0) x with
    | none => rfl
    | some a => simp only [Option.bind_eq_bind, Option.bind_some, all_congr hg hT n (one_size hg hx h).1]

/-- What `n` sequences make is far below what an `int` can hold. -/
theorem In.Good.size_le {max n lits : Nat} {l : List Seq} {x : State} (h : g.Good max) (e : g.decoded n lits = some (l, x)) : made l + x.lits ≤ lits + n * 131075 ∧ (l.map fun q => q.ll).sum + x.lits = lits := by
  unfold In.decoded at e; split at e
  · cases e
  · exact (all_size h n h.start e).1
theorem In.Good.small {max n lits : Nat} {l : List Seq} {x : State} (h : g.Good max) (e : g.decoded n lits = some (l, x)) : Small x.r ∧ ∀ q ∈ l, q.ll < 2 ^ 63 ∧ q.ml < 2 ^ 63 ∧ q.off < 2 ^ 63 ∧ 3 ≤ q.ml ∧ 1 ≤ q.off := by
  unfold In.decoded at e; split at e
  · cases e
  · exact (all_size h n h.start e).2
/-- The sum that Go looks at says which functions will do. -/
theorem In.Good.few {max : Nat} (h : g.Good max) (e : max + g.log .off + g.log .ml + g.log .ll ≤ 56) : g.Few := by
  refine ⟨fun p => g.most p + g.log p, fun p c hc => ?_, ?_⟩
  · have a := h.cells p c hc
    have : c.bits ≤ g.log p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (by have := a.1.next; omega)
    have := a.2; dsimp only; omega
  · have := h.max.1; dsimp only; omega
/-- Nothing overflows. -/
theorem In.Gives.sums {max n lits : Nat} {o : Out} {l : List Seq} {x : State} (h : g.Good max) (e : g.Gives n lits o) (q : g.decoded n lits = some (l, x)) :
    o.ret = 0 ∧ 0 ≤ o.seqSize ∧ 0 ≤ o.litRemain ∧ o.seqSize + o.litRemain ≤ lits + n * 131075 := by
  have := h.size_le q
  unfold In.Gives at e; rw [q] at e
  obtain ⟨a, rfl, -, -, -, b, s⟩ := e
  exact ⟨a, by omega, by omega, by rw [b, s]; have := this.1; omega⟩
/-- The end of `decode`: no error. -/
theorem In.Gives.done {m n lits : Nat} {o : Out} {z : Int} (e : g.Gives n lits o) (hr : o.ret = 0) (hu : o.used = 64) (hz : g.decoded n lits ≠ none → z = o.seqSize + o.litRemain) (hm : z ≤ m) :
    g.Done n lits m o.seqs o.prev z := by
  unfold In.Gives at e; split at e
  · rename_i l x q
    obtain ⟨-, rfl, ⟨⟨-, c⟩, a⟩, -, p, b, s⟩ := e
    have := hz (by rw [q]; exact Option.some_ne_none _)
    exact ⟨x, q, by omega, p, by omega, by omega⟩
  · omega
/-- An error. -/
theorem In.Gives.refused {m n lits : Nat} {o : Out} (e : g.Gives n lits o) (hr : g.decoded n lits ≠ none → o.ret ≠ 0 ∨ o.litRemain < 0 ∨ m < o.seqSize + o.litRemain ∨ o.used ≠ 64) :
    g.Refused n lits m := by
  intro l x q hp
  have hr := hr (by rw [q]; exact Option.some_ne_none _)
  unfold In.Gives at e; rw [q] at e
  obtain ⟨a, rfl, ⟨⟨c0, c⟩, d⟩, -, p, b, s⟩ := e
  omega
/-- After an error, `iteration` is the number of a sequence. -/
theorem In.Gives.index {n lits : Nat} {o : Out} (e : g.Gives n lits o) (hr : o.ret ≠ 0) : 0 ≤ o.iteration ∧ o.iteration < n := by
  unfold In.Gives at e; split at e
  · exact absurd e.1 hr
  · rcases e with ⟨-, a⟩ | ⟨a, -⟩
    · exact a
    · exact absurd a hr
end Zstd.Dec
