import TCB.Block
import Bridge.FrontFacts
import Bridge.PackedFacts
import Bridge.DecFacts
import Bridge.CodedFacts
import Bridge.EncodedFacts
/-! A block has one reading, so a decoder that follows the stream in any way agrees with the encoder. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input
open Zstd.Huff (Decodes Decodes4 slot every stream start)
theorem ext_getD {a b : List Nat} (h : a.length = b.length) (e : ∀ i, i < a.length → a.getD i 0 = b.getD i 0) : a = b := by
  refine List.ext_getElem h fun i h1 h2 => ?_
  have := e i h1; simpa [h1, h2] using this
theorem decodes_one {T N p} {a b : List Nat} (h : a.length = b.length) (x : Decodes T N p a) (y : Decodes T N p b) : a = b :=
  ext_getD h fun i hi => (x.1 i hi).1.trans (y.1 i (h ▸ hi)).1.symm
theorem slots_one {a b : List Nat} (h : a.length = b.length) (e : ∀ i, i < 4 → slot a i = slot b i) : a = b := by
  refine ext_getD h fun j hj => ?_
  have hp : 0 < every a.length := by unfold every; omega
  have hd := Nat.div_add_mod j (every a.length); have hm := Nat.mod_lt j hp
  have h4 : j / every a.length < 4 := by rw [Nat.div_lt_iff_lt_mul hp]; unfold every; omega
  have at' : ∀ l : List Nat, l.length = a.length → l.getD j 0 = (slot l (j / every a.length)).getD (j % every a.length) 0 := fun l hl => by
    unfold slot; rw [hl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm, ite_true, List.getElem?_drop, hd]
  rw [at' a rfl, at' b h.symm, e _ h4]
theorem streams_one {four data a b lens L} (T : Huff.Table) (r : Reads T lens L) (h : a.length = b.length) (x : Streams four [] data a lens L) (y : Streams four [] data b lens L) : a = b := by
  unfold Streams at x y
  cases four with
  | false =>
    obtain ⟨s, e, -, -, x⟩ := x; obtain ⟨s', e', -, -, y⟩ := y
    simp only [List.nil_append] at e e'; subst e; subst e'
    exact decodes_one h (x T r) (y T r)
  | true =>
    obtain ⟨-, s, e, -, x⟩ := x; obtain ⟨-, s', e', -, y⟩ := y
    simp only [List.nil_append] at e e'; subst e; subst e'
    exact slots_one h fun i hi => decodes_one (by simp [slot, h]) ((x T r).streams i hi).2 ((y T r).streams i hi).2

theorem sized_one {t t' n n' : Nat} {h h' x y : List Nat} (ht : t < 4) (ht' : t' < 4) (a : Sized t n h) (b : Sized t' n' h') (e : h ++ x = h' ++ y) : t = t' ∧ n = n' ∧ h = h' ∧ x = y := by
  rcases a with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp only [le, List.cons_append, List.nil_append, List.cons.injEq] at e <;>
    first
      | (exfalso; omega)
      | (have q : t = t' ∧ n = n' := by omega
         obtain ⟨rfl, rfl⟩ := q; exact ⟨rfl, rfl, rfl, by simpa using e⟩)
theorem sized_first {t n : Nat} {h x : List Nat} (ht : t < 4) (a : Sized t n h) : (h ++ x).getD 0 0 % 4 = t := by
  rcases a with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [le] <;> omega
theorem sizes_first {t n s : Nat} {four} {h x : List Nat} (ht : t < 4) (a : Sizes t four n s h) : (h ++ x).getD 0 0 % 4 = t := by
  rcases a with ⟨a, b, rfl⟩ | ⟨-, ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩⟩ <;> cases four <;> simp [le] <;> omega
theorem sizes_one {t n s n' s' : Nat} {four four'} {h h' x y : List Nat} (a : Sizes t four n s h) (b : Sizes t four' n' s' h') (e : h ++ x = h' ++ y) :
    four = four' ∧ n = n' ∧ s = s' ∧ h = h' ∧ x = y := by
  rcases a with ⟨a, a', rfl⟩ | ⟨rfl, ⟨a, a', rfl⟩ | ⟨a, a', rfl⟩⟩ <;> rcases b with ⟨b, b', rfl⟩ | ⟨rfl, ⟨b, b', rfl⟩ | ⟨b, b', rfl⟩⟩ <;> try cases four
  all_goals try cases four'
  all_goals simp only [le, List.cons_append, List.nil_append, List.cons.injEq, ite_true, Bool.false_eq_true, ite_false] at e
  all_goals first
    | (exfalso; omega)
    | (have q : n = n' ∧ s = s' := by omega
       obtain ⟨rfl, rfl⟩ := q; exact ⟨rfl, rfl, rfl, rfl, by simpa using e⟩)
theorem mixed {t t' : Nat} {h h' x y : List Nat} (p : ∀ x, (h ++ x).getD 0 0 % 4 = t) (q : ∀ x, (h' ++ x).getD 0 0 % 4 = t') (n : t ≠ t') (e : h ++ x = h' ++ y) : False :=
  n ((p x).symm.trans (e ▸ q y))

theorem literals_one {t t1 t2 a a' x y lits lits'} (g : ∀ lens L, t = some (lens, L) → ∃ T, Reads T lens L) (A : Literals t t1 a lits) (B : Literals t t2 a' lits') (e : a ++ x = a' ++ y) :
    t1 = t2 ∧ a = a' ∧ x = y ∧ lits = lits' := by
  cases A with
  | raw s =>
    cases B with
    | raw z =>
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨-, n, rfl, e2⟩ := sized_one (by decide) (by decide) s z e
      obtain ⟨rfl, rfl⟩ := List.append_inj e2 n; exact ⟨rfl, rfl, rfl, rfl⟩
    | rle _ z =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sized_first (by decide) s) (fun _ => sized_first (by decide) z) (by decide) e).elim
    | packed z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sized_first (by decide) s) (fun _ => sizes_first (by decide) z) (by decide) e).elim
    | again o' z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sized_first (by decide) s) (fun _ => sizes_first (by decide) z) (by decide) e).elim
  | rle _ s =>
    cases B with
    | raw z =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sized_first (by decide) s) (fun _ => sized_first (by decide) z) (by decide) e).elim
    | rle _ z =>
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨-, rfl, rfl, e2⟩ := sized_one (by decide) (by decide) s z e
      obtain ⟨e3, rfl⟩ := List.append_inj e2 rfl; cases e3; exact ⟨rfl, rfl, rfl, rfl⟩
    | packed z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sized_first (by decide) s) (fun _ => sizes_first (by decide) z) (by decide) e).elim
    | again o' z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sized_first (by decide) s) (fun _ => sizes_first (by decide) z) (by decide) e).elim
  | packed s b =>
    cases B with
    | raw z =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sizes_first (by decide) s) (fun _ => sized_first (by decide) z) (by decide) e).elim
    | rle _ z =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sizes_first (by decide) s) (fun _ => sized_first (by decide) z) (by decide) e).elim
    | packed z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨rfl, n, m, rfl, e2⟩ := sizes_one s z e
      obtain ⟨rfl, rfl⟩ := List.append_inj e2 m
      obtain ⟨ws, d, -, -, l, u, v, st, ⟨T, r⟩, -⟩ := b; obtain ⟨ws', d', t', w', l', -, -, st', -⟩ := b'
      obtain ⟨rfl, rfl⟩ := u _ _ t'; obtain rfl := v _ w'; obtain rfl := l.symm.trans l'
      exact ⟨rfl, rfl, rfl, streams_one T r n st st'⟩
    | again o' z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sizes_first (by decide) s) (fun _ => sizes_first (by decide) z) (by decide) e).elim
  | again o s b =>
    cases B with
    | raw z =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sizes_first (by decide) s) (fun _ => sized_first (by decide) z) (by decide) e).elim
    | rle _ z =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sizes_first (by decide) s) (fun _ => sized_first (by decide) z) (by decide) e).elim
    | packed z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      exact (mixed (fun _ => sizes_first (by decide) s) (fun _ => sizes_first (by decide) z) (by decide) e).elim
    | again o' z b' =>
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨rfl, n, m, rfl, e2⟩ := sizes_one s z e
      obtain ⟨rfl, rfl⟩ := List.append_inj e2 m
      obtain ⟨T, r⟩ := g _ _ o
      rw [o] at o'; cases o'
      exact ⟨rfl, rfl, rfl, streams_one T r n b b'⟩

theorem literals_good {t t' a lits} (g : ∀ lens L, t = some (lens, L) → ∃ T, Reads T lens L) (A : Literals t t' a lits) : ∀ lens L, t' = some (lens, L) → ∃ T, Reads T lens L := by
  cases A with
  | raw _ => exact g
  | rle _ _ => exact g
  | packed _ b => intro _ _ e; cases e; obtain ⟨_, _, _, _, _, _, _, _, r, _⟩ := b; exact r
  | again _ _ _ => exact g

/-- A decoder that agrees with the encoder and takes a section from the front of these bytes, in whatever way, takes this one, gets these literals, and agrees with the encoder then. -/
theorem Continues.follow {d e : Held} {dict dict' : Option Held} {sect lits a l' x y : List Nat} {h h' : Tree} (c : Continues d dict e dict' sect lits) (g : (d.standing dict).Agrees h) (ok : Tree.Good h)
    (r : Literals h h' a l') (q : sect ++ x = a ++ y) : a = sect ∧ y = x ∧ l' = lits ∧ (e.standing dict').Agrees h' ∧ Tree.Good h' := by
  obtain ⟨k, s, z⟩ := c h g
  obtain ⟨rfl, rfl, rfl, rfl⟩ := literals_one ok s r q
  exact ⟨rfl, rfl, rfl, z, literals_good ok s⟩
theorem default_valid : ∀ p, Fse.Valid (default' p).1 (default' p).2
  | .ll => ⟨by decide, by decide, by decide⟩ | .ml => ⟨by decide, by decide, by decide⟩ | .off => ⟨by decide, by decide, by decide⟩
def Kept.Good : Kept → Prop | .rle _ => True | .fse L c => Fse.Valid L c
theorem described_good {p old m b k} (g : ∀ L c, old = some (.fse L c) → Fse.Valid L c) (h : Described p old m b k) : k.Good := by
  cases h with
  | predefined => exact default_valid p
  | rle => trivial
  | fse _ _ _ v _ => exact v
  | again o => exact g _ _ o
theorem cell_next {p k u c} (g : Kept.Good k) (hu : u < 2 ^ k.log) (h : k.cell p u = some c) : c.next + 2 ^ c.bits ≤ 2 ^ k.log := by
  cases k with
  | rle k => simp only [Kept.cell, Option.map_eq_some_iff] at h; obtain ⟨r, -, rfl⟩ := h; simp [Kept.log]
  | fse L c => simp only [Kept.cell, Option.map_eq_some_iff] at h; obtain ⟨r, -, rfl⟩ := h; exact (cell_ok g hu).2.2

section
variable {T T' : Part → Nat → Cell} {log : Part → Nat} (same : ∀ p u, u < 2 ^ log p → T p u = T' p u) (small : ∀ p u, u < 2 ^ log p → (T p u).next + 2 ^ (T p u).bits ≤ 2 ^ log p)
include same small
theorem states_same {N p : Nat} {s : Part → Cell} (hs : ∀ p, (s p).next + 2 ^ (s p).bits ≤ 2 ^ log p) : states T N s p = states T' N s p ∧
    ∀ s' q, states T N s p = some (s', q) → ∀ p, (s' p).next + 2 ^ (s' p).bits ≤ 2 ^ log p := by
  unfold states
  cases h1 : take N p (s .ll).bits with
  | none => exact ⟨rfl, fun _ _ h => by cases h⟩
  | some a =>
    obtain ⟨l, p1⟩ := a; simp only [Option.bind_eq_bind, Option.bind_some]
    cases h2 : take N p1 (s .ml).bits with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some a =>
      obtain ⟨m, p2⟩ := a; simp only [Option.bind_some]
      cases h3 : take N p2 (s .off).bits with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some a =>
        obtain ⟨o, p3⟩ := a; simp only [Option.bind_some]
        have k1 : (s .ll).next + l < 2 ^ log .ll := by have := (take_lt h1).1; have := hs .ll; omega
        have k2 : (s .ml).next + m < 2 ^ log .ml := by have := (take_lt h2).1; have := hs .ml; omega
        have k3 : (s .off).next + o < 2 ^ log .off := by have := (take_lt h3).1; have := hs .off; omega
        refine ⟨by rw [same _ _ k1, same _ _ k2, same _ _ k3], fun s' q h => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        intro p; cases p <;> exact small _ _ ‹_›
theorem all_same {N : Nat} : ∀ n (x : State), (∀ p, (x.s p).next + 2 ^ (x.s p).bits ≤ 2 ^ log p) → all T N n x = all T' N n x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    have e : one T N (n == 0) x = one T' N (n == 0) x ∧ ∀ q y, one T N (n == 0) x = some (q, y) → ∀ p, (y.s p).next + 2 ^ (y.s p).bits ≤ 2 ^ log p := by
      unfold one
      cases Seq.nums N x.s x.p with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some a =>
        obtain ⟨v, p⟩ := a
        obtain ⟨e, k⟩ := states_same same small (N := N) (p := p) hx
        simp only [Option.bind_eq_bind, Option.bind_some, e]
        refine ⟨trivial, fun q y h => ?_⟩
        split at h
        · split at h
          · cases h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hx
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨s, p'⟩, h1, h2⟩ := h
          dsimp only at h2; split at h2
          · cases h2
          · simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2; exact k _ _ (e.trans h1)
    simp only [all, ← e.1, Option.bind_eq_bind]
    cases h : one T N (n == 0) x with
    | none => rfl
    | some a => obtain ⟨q, y⟩ := a; simp only [Option.bind_some, all_same n y (e.2 q y h)]
theorem sequences_same {prev inn n lits} : sequences T log prev inn n lits = sequences T' log prev inn n lits := by
  unfold sequences
  split
  · rfl
  · unfold begin'
    cases h1 : take (Huff.stream inn) (Huff.start inn) (log .ll) with
    | none => rfl
    | some a =>
      obtain ⟨l, p1⟩ := a; simp only [Option.bind_eq_bind, Option.bind_some]
      cases h2 : take (Huff.stream inn) p1 (log .off) with
      | none => rfl
      | some a =>
        obtain ⟨o, p2⟩ := a; simp only [Option.bind_some]
        cases h3 : take (Huff.stream inn) p2 (log .ml) with
        | none => rfl
        | some a =>
          obtain ⟨m, p3⟩ := a; simp only [Option.bind_some]
          have k1 := (take_lt h1).1; have k2 := (take_lt h2).1; have k3 := (take_lt h3).1
          have e : (fun | Part.ll => T .ll l | .ml => T .ml m | .off => T .off o : Part → Cell) = fun | .ll => T' .ll l | .ml => T' .ml m | .off => T' .off o := by
            funext p; cases p <;> exact same _ _ ‹_›
          exact (all_same same small _ _ fun p => by cases p <;> exact small _ _ ‹_›).trans (congrArg (fun s => all T' (Huff.stream inn) n { p := p3, s := s, r := prev, lits := lits }) e)
end

theorem Same.nil : Same [] [] := fun _ _ _ _ h h' => Option.some.inj (h.symm.trans h')
theorem front_first {old n k front} {s : List Nat} (h : 0 < n) (f : Front old n k front) : front ++ s ≠ [0] := by
  obtain ⟨m, b, -, rfl⟩ := f
  unfold howMany; split
  · intro e; simp at e
  · split <;> intro e <;> simp at e
theorem section_one {l l' b old n n'} (g : ∀ p L c, old p = some (.fse L c) → Fse.Valid L c) (hb : ∀ v ∈ b, v < 256) (A : Section l b old n) (B : Section l' b old n') : n = n' ∧ Same l l' := by
  rcases A with ⟨rfl, ea, rfl⟩ | ⟨nl, k, f, s, F, sq, ea, rfl⟩ <;> rcases B with ⟨rfl, eb, rfl⟩ | ⟨nl', k', f', s', F', sq', eb, rfl⟩
  · exact ⟨rfl, .nil⟩
  · exact absurd (eb.symm.trans ea) (front_first (List.length_pos_iff.2 nl') F')
  · exact absurd (ea.symm.trans eb) (front_first (List.length_pos_iff.2 nl) F)
  · subst ea
    obtain ⟨len, rfl, rfl, rfl⟩ := oneFront _ _ _ _ _ _ _ _ _ _ (fun _ _ h => h) hb F F' eb
    refine ⟨rfl, fun prev lits x y hx hy => ?_⟩
    obtain ⟨T, tc, sq⟩ := sq; obtain ⟨T', tc', sq'⟩ := sq'
    obtain ⟨m, by1, d, -⟩ := F
    obtain ⟨q, r, left⟩ := x; obtain ⟨q', r', left'⟩ := y
    obtain ⟨z, a⟩ := sq prev lits q r left hx; obtain ⟨z', a'⟩ := sq' prev lits q' r' left' hy
    rw [← len, ← sequences_same (T := T) (T' := T') (fun p u hu => Option.some.inj ((tc p u hu).symm.trans (tc' p u hu)))
      (fun p u hu => cell_next (described_good (g p) (d p)) hu (tc p u hu)), a] at a'
    simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at a'
    obtain ⟨rfl, -, -, rfl, rfl⟩ := a'; rfl
theorem top_one {l l' : Bool} {t t' n n' : Nat} {x y : List Nat} (ht : t < 4) (ht' : t' < 4) (hn : n ≤ 2 ^ 17) (hn' : n' ≤ 2 ^ 17) (e : top l t n ++ x = top l' t' n' ++ y) : l = l' ∧ t = t' ∧ n = n' ∧ x = y := by
  simp only [top, le, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  cases l <;> cases l' <;> simp only [Bool.toNat_false, Bool.toNat_true] at e1 e2 e3 <;> first | (exfalso; omega) | exact ⟨rfl, by omega, by omega, e4⟩
/-- A block says where it ends, whatever comes behind it. -/
theorem Block.ends {last last' h h1 h' h2 out out' l1 l2 lits1 lits2} {x y : List Nat} (A : Block last h h1 out l1 lits1) (B : Block last' h' h2 out' l2 lits2) (e : out ++ x = out' ++ y) : out = out' ∧ x = y := by
  have key {t t' n n' : Nat} {c c' : List Nat} (ht : t < 4) (ht' : t' < 4) (hn : n ≤ 2 ^ 17) (hn' : n' ≤ 2 ^ 17) (e : (top last t n ++ c) ++ x = (top last' t' n' ++ c') ++ y)
      (s : t = t' → n = n' → c.length = c'.length) : top last t n ++ c = top last' t' n' ++ c' ∧ x = y := by
    rw [List.append_assoc, List.append_assoc] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := top_one ht ht' hn hn' e
    obtain ⟨rfl, rfl⟩ := List.append_inj ‹c ++ x = c' ++ y› (s rfl rfl); exact ⟨rfl, rfl⟩
  cases A <;> cases B <;> simp only [List.append_assoc (top _ _ _)] at e ⊢ <;> refine key (by decide) (by decide) (by assumption) (by assumption) e fun h1 h2 => ?_ <;> first
    | exact absurd h1 (by decide)
    | exact h2
    | rfl

/-- **A block has one reading**, whatever comes behind it. -/
theorem Block.one {last last' h h1 h2 out out' l1 l2 lits1 lits2} {x y : List Nat} (g : h.Good) (hb : ∀ b ∈ out, b < 256) (A : Block last h h1 out l1 lits1) (B : Block last' h h2 out' l2 lits2) (e : out ++ x = out' ++ y) :
    out' = out ∧ y = x ∧ last' = last ∧ h2 = h1 ∧ lits2 = lits1 ∧ Same l1 l2 := by
  obtain ⟨rfl, rfl⟩ := A.ends B e
  refine ⟨rfl, rfl, ?_⟩
  generalize ho : out = out' at B
  cases A with
  | raw n =>
    cases B with
    | raw m => obtain ⟨rfl, -, -, rfl⟩ := top_one (by decide) (by decide) n m ho; exact ⟨rfl, rfl, rfl, .nil⟩
    | rle _ m => exact absurd (top_one (by decide) (by decide) n m ho).2.1 (by decide)
    | compressed m _ _ => exact absurd (top_one (by decide) (by decide) n m ho).2.1 (by decide)
  | rle _ n =>
    cases B with
    | raw m => exact absurd (top_one (by decide) (by decide) n m ho).2.1 (by decide)
    | rle _ m => obtain ⟨rfl, -, rfl, e⟩ := top_one (by decide) (by decide) n m ho; cases e; exact ⟨rfl, rfl, rfl, .nil⟩
    | compressed m _ _ => exact absurd (top_one (by decide) (by decide) n m ho).2.1 (by decide)
  | compressed n a b =>
    cases B with
    | raw m => exact absurd (top_one (by decide) (by decide) n m ho).2.1 (by decide)
    | rle _ m => exact absurd (top_one (by decide) (by decide) n m ho).2.1 (by decide)
    | compressed m a' b' =>
      obtain ⟨rfl, -, -, e⟩ := top_one (by decide) (by decide) n m ho
      obtain ⟨t, rfl, rfl, rfl⟩ := literals_one g.tree a a' e
      obtain ⟨s, q⟩ := section_one g.tables (fun v hv => hb v (by simp only [List.mem_append]; exact .inr (.inr hv))) b b'
      refine ⟨rfl, ?_, rfl, q⟩
      cases h1; cases h2; simp_all
theorem Block.good {last h h' out l lits} (g : h.Good) (A : Block last h h' out l lits) : h'.Good := by
  cases A with
  | raw => exact g
  | rle => exact g
  | compressed _ a b =>
    refine ⟨literals_good g.tree a, fun p L c e => ?_⟩
    rcases b with ⟨-, -, b⟩ | ⟨-, k, f, s, F, -, -, b⟩
    · exact g.tables p L c (b ▸ e)
    · rw [b] at e
      obtain ⟨m, by1, d, -⟩ := F
      have := described_good (g.tables p) (d p); rwa [Option.some.inj e] at this
/-- The same for a block of literals alone. -/
theorem Alone.follow {last last' d e dict dict' out lits a l' lits' x y} {h h' : Keeps} (c : Alone last d dict e dict' out lits) (g : (d.standing dict).Agrees h.tree) (ok : h.Good) (hb : ∀ b ∈ out, b < 256)
    (r : Block last' h h' a l' lits') (q : out ++ x = a ++ y) : a = out ∧ y = x ∧ last' = last ∧ lits' = lits ∧ Same [] l' ∧ h'.tables = h.tables ∧ (e.standing dict').Agrees h'.tree ∧ h'.Good := by
  obtain ⟨k, s, t, z⟩ := c h g
  obtain ⟨rfl, rfl, rfl, rfl, rfl, v⟩ := s.one ok hb r q
  exact ⟨rfl, rfl, rfl, rfl, v, t, z, s.good ok⟩

/-! What the caller of encodeBlock gets from `Encoded`. -/
theorem Block.top_rle {last last' h h' l lits v n} (A : Block last h h' (top last' 1 n ++ [v]) l lits) (hn : n ≤ 2 ^ 17) : l = [] := by
  generalize ho : top last' 1 n ++ [v] = out at A
  cases A with
  | raw => rfl
  | rle => rfl
  | compressed m _ _ => exact absurd (top_one (by decide) (by decide) hn m ho).2.1 (by decide)
theorem makes_nil {w hist prev org} : Makes w hist prev [] org org prev := ⟨[], org.length, _, _, rfl, rfl, by simp⟩
theorem makes_one {w hist prev l l' lits a b r r'} (s : Same l l') (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) (M : Makes w hist prev l lits a r) (N : Makes w hist prev l' lits b r') : b = a ∧ r' = r := by
  obtain ⟨q, k, t, o, x, y, z⟩ := M; obtain ⟨q', k', t', o', x', y', z'⟩ := N
  cases s _ _ _ _ x x'
  rw [y] at y'; cases y'
  exact ⟨(oct_inj ha hb (List.append_cancel_left (z.symm.trans z'))).symm, rfl⟩
/-- A decoder that the encoder is right about, with the offsets `prev` and the output `hist`, for which the sequences make `org`. However it reads the block, it stops at the right byte, gets `org`, and the encoder is
right about it again. Its offsets are the old ones if the encoder has gone back to those, or if the block is an RLE_Block. Else they are those of the sequences. -/
theorem Encoded.decodes {last last' popped d e out l l' lits lits' org org' w hist prev r r' a x y} {h h' : Keeps} (E : Encoded last d e popped out l lits org) (g : d.Right h) (ok : h.Good)
    (hb : ∀ b ∈ out, b < 256) (ho : ∀ b ∈ org, b < 256) (ho' : ∀ b ∈ org', b < 256) (M : Makes w hist prev l lits org r)
    (B : Block last' h h' a l' lits') (N : Makes w hist prev l' lits' org' r') (q : out ++ x = a ++ y) :
    y = x ∧ last' = last ∧ org' = org ∧ e.Right h' ∧ h'.Good ∧ ((popped = true ∨ ∃ v n, n ≤ 2 ^ 17 ∧ out = top last 1 n ++ [v]) → r' = prev) ∧ (popped = false → (¬ ∃ v n, out = top last 1 n ++ [v]) → r' = r) := by
  rcases E with ⟨rfl, C⟩ | ⟨p, C⟩
  · obtain ⟨k, s, z⟩ := C h g
    obtain ⟨rfl, rfl, rfl, rfl, rfl, v⟩ := s.one ok hb B q
    obtain ⟨rfl, rfl⟩ := makes_one v ho ho' M N
    refine ⟨rfl, rfl, rfl, z, s.good ok, fun p => ?_, fun _ _ => rfl⟩
    rcases p with p | ⟨v, n, hn, rfl⟩
    · cases p
    · cases s.top_rle hn; obtain ⟨_, _, _, _, e, -⟩ := M; cases e; rfl
  · obtain ⟨k, s, z⟩ := C h g
    obtain ⟨rfl, rfl, rfl, rfl, rfl, v⟩ := s.one ok hb B q
    obtain ⟨rfl, rfl⟩ := makes_one v ho ho' makes_nil N
    refine ⟨rfl, rfl, rfl, z, s.good ok, fun _ => rfl, fun p' n => ?_⟩
    rcases p with p | p
    · rw [p] at p'; cases p'
    · exact absurd p n
/-- And there is such a reading, with the numbers and the literals that `Encoded` names. -/
theorem Encoded.reads {last popped d e out l lits org w hist prev r} {h : Keeps} (E : Encoded last d e popped out l lits org) (g : d.Right h) (M : Makes w hist prev l lits org r) :
    ∃ h' l' lits' r', Block last h h' out l' lits' ∧ Makes w hist prev l' lits' org r' ∧ e.Right h' := by
  rcases E with ⟨-, C⟩ | ⟨-, C⟩ <;> obtain ⟨k, s, z⟩ := C h g
  · exact ⟨k, _, _, _, s, M, z⟩
  · exact ⟨k, _, _, _, s, makes_nil, z⟩
theorem oneBlock : OneBlock := fun _ _ _ _ _ _ _ _ _ _ _ _ _ g hb A B e => ⟨A.one g hb B e, A.good g⟩
theorem returned : Returned := fun _ _ _ _ _ _ _ _ _ _ _ _ _ E g ok hb ho M =>
  ⟨let ⟨a, b, c, d, x, y, _⟩ := E.reads g M; ⟨a, b, c, d, x, y⟩, fun _ _ _ _ _ _ _ _ _ B N ho' q => E.decodes g ok hb ho ho' M B N q⟩
end Zstd.Written
