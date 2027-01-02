import TCB.File
import Bridge.OneBlock
import Bridge.FileFacts
/-! A block that `encode` writes in parts: the sequences of each part make a part of the block, and `resolveReps` keeps what they mean. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec
/-! ### Cutting the sequences -/
theorem resolve_append : ∀ {l1 l2 : List Num} {r : Prev} {n : Nat}, resolve (l1 ++ l2) r n = (resolve l1 r n).bind fun x => (resolve l2 x.2.1 x.2.2).map fun y => (x.1 ++ y.1, y.2)
  | [], l2, r, n => by simp only [List.nil_append, resolve, Option.bind_some]; cases resolve l2 r n <;> rfl
  | q :: l1, l2, r, n => by
    simp only [List.cons_append, resolve]
    split
    · rfl
    · rw [resolve_append]
      cases resolve l1 (offset q.off q.ll r).2 (n - q.ll) with
      | none => rfl
      | some x => simp only [Option.bind_some, Option.map_some]; cases resolve l2 x.2.1 x.2.2 <;> rfl
/-- It only takes from the literals. -/
theorem resolve_fewer : ∀ {l : List Num} {r r' : Prev} {n m : Nat} {q : List Seq} {left : Nat}, resolve l r n = some (q, r', left) → (l.map (·.ll)).sum ≤ m → resolve l r m = some (q, r', m - (l.map (·.ll)).sum)
  | [], r, r', n, m, q, left, h, _ => by simp only [resolve, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl, -⟩ := h; simp
  | a :: l, r, r', n, m, q, left, h, z => by
    simp only [List.map_cons, List.sum_cons] at z
    simp only [resolve] at h ⊢
    split at h
    · cases h
    · next c =>
      obtain ⟨⟨q', r1, k⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
      rw [ite_eq_right (fun x => c (x.imp id fun y => absurd y (by omega))), resolve_fewer h1 (m := m - a.ll) (by omega)]
      simp only [Option.map_some, List.map_cons, List.sum_cons]; congr 3; omega
theorem exec_append {w : Nat} : ∀ {a b : List Seq} {l o : List (BitVec 8)}, exec w (a ++ b) l o = (exec w a l o).bind fun x => exec w b x.1 x.2
  | [], _, _, _ => rfl
  | q :: a, b, l, o => by 
    simp only [List.cons_append, exec]
    split
    · rfl
    · exact exec_append
theorem copy_grows {f : Nat} : ∀ (n : Nat) (o : List (BitVec 8)), o <+: copy f n o
  | 0, _ => List.prefix_refl _
  | n + 1, o => by rw [copy]; exact (List.prefix_append _ _).trans (copy_grows n _)
theorem exec_grows {w : Nat} : ∀ {q : List Seq} {l o l' o' : List (BitVec 8)}, exec w q l o = some (l', o') → o <+: o'
  | [], _, _, _, _, h => by simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ List.prefix_refl _
  | a :: q, l, o, l', o', h => by
    simp only [exec] at h; split at h
    · cases h
    · exact ((List.prefix_append _ _).trans (copy_grows _ _)).trans (exec_grows h)
/-- The literals behind the last that it takes don't matter. -/
theorem exec_fewer {w : Nat} : ∀ {q : List Seq} {a b o x o' : List (BitVec 8)}, exec w q (a ++ b) o = some (x, o') → (q.map (·.ll)).sum ≤ a.length → ∃ a', exec w q a o = some (a', o') ∧ x = a' ++ b ∧ a'.length = a.length - (q.map (·.ll)).sum
  | [], a, b, o, x, o', h, _ => by simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨a, rfl, rfl, by simp⟩
  | s :: q, a, b, o, x, o', h, z => by
    simp only [List.map_cons, List.sum_cons] at z
    simp only [exec] at h ⊢
    split at h
    · cases h
    · next c =>
      rw [ite_eq_right (fun y => c (by rcases y with y | y; · omega
                                       · exact .inr y))]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at h
      obtain ⟨a', h1, h2, h3⟩ := exec_fewer h (by rw [List.length_drop]; omega)
      exact ⟨a', h1, h2, by rw [h3, List.length_drop]; simp only [List.map_cons, List.sum_cons]; omega⟩
theorem exec_wider {w w' : Nat} (z : w ≤ w') : ∀ {q : List Seq} {l o : List (BitVec 8)} {x}, exec w q l o = some x → exec w' q l o = some x
  | [], _, _, _, h => h
  | s :: q, l, o, x, h => by
    simp only [exec] at h ⊢; split at h
    · cases h
    · next c => rw [ite_eq_right (fun y => c (by omega))]; exact exec_wider z h
variable {w w' : Nat} {hist a b org : List Nat} {p r : Prev} {l l1 l2 : List Num}
theorem Makes.wider (z : w ≤ w') (h : Makes w hist p l a org r) : Makes w' hist p l a org r := by
  obtain ⟨s, left, rest, o, x, y, e⟩ := h; exact ⟨s, left, rest, o, x, exec_wider z y, e⟩
/-- The first sequences with their literals make the front of the block, and the others go on from there. -/
theorem Makes.cut (h : Makes w hist p (l1 ++ l2) (a ++ b) org r) (e : (l1.map (·.ll)).sum = a.length) :
    ∃ r1, let n := a.length + (l1.map (·.ml)).sum; n ≤ org.length ∧ Makes w hist p l1 a (org.take n) r1 ∧ Makes w (hist ++ org.take n) r1 l2 b (org.drop n) r := by
  obtain ⟨s, left, rest, o, x, y, z⟩ := h
  rw [resolve_append] at x
  obtain ⟨⟨s1, r1, k⟩, x1, x2⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨⟨s2, r2, k2⟩, x4, x3⟩ := Option.map_eq_some_iff.1 x2
  simp only [Prod.mk.injEq] at x3; obtain ⟨rfl, rfl, rfl⟩ := x3
  have u := resolve_sums x1
  rw [List.length_append] at u x1
  have kb : k = b.length := by omega
  subst kb
  rw [exec_append, List.map_append] at y
  obtain ⟨⟨t, o1⟩, y1, y2⟩ := Option.bind_eq_some_iff.1 y
  obtain ⟨t', y3, rfl, t0⟩ := exec_fewer y1 (by rw [u.1, List.length_map]; omega)
  rw [u.1, List.length_map, e, Nat.sub_self] at t0
  obtain rfl := List.eq_nil_of_length_eq_zero t0
  have n1 := Exe.exec_length y3
  have g := exec_grows y2
  simp only [List.length_nil, List.length_map, u.2.1, e] at n1
  obtain ⟨m, g⟩ := g
  have q : o1 ++ (m ++ rest) = (hist.map (BitVec.ofNat 8)) ++ (org.map (BitVec.ofNat 8)) := by rw [← z, ← g, List.append_assoc]
  have len := congrArg List.length q; simp only [List.length_append, List.length_map] at len
  have o1e : o1 = hist.map (BitVec.ofNat 8) ++ (org.take (a.length + (l1.map (·.ml)).sum)).map (BitVec.ofNat 8) := by
    have q := congrArg (List.take o1.length) q
    rw [List.take_left, List.take_append, List.take_of_length_le (by rw [List.length_map]; omega), ← List.map_take, List.length_map] at q
    rw [q]; congr 3; omega
  refine ⟨r1, by omega, ⟨s1, 0, [], o1, ?_, y3, by rw [o1e, List.append_nil]⟩, ⟨s2, k2, rest, o, x4, ?_, ?_⟩⟩
  · have := resolve_fewer x1 (m := a.length) (by omega); rwa [e, Nat.sub_self] at this
  · rw [List.map_append, ← o1e]; exact y2
  · rw [z, ← List.map_append, ← List.map_append, List.append_assoc, List.take_append_drop, List.map_append]
/-! ### `resolveReps` -/
/-- The offset number that it gives a sequence: `c` is what the match finder had, and `d` what the decoder has. -/
def again (c d : Prev) (q : Num) : Nat := let o := (offset q.off q.ll c).1; if q.off ≤ 3 ∧ o ≠ (offset q.off q.ll d).1 then o + 3 else q.off
def resolved : (c d : Prev) → List Num → List Num
  | _, _, [] => []
  | c, d, q :: l => let q' := { q with off := again c d q }; q' :: resolved (offset q.off q.ll c).2 (offset q'.off q.ll d).2 l
theorem offset_far {v ll : Nat} {d : Prev} (h : 3 < v) : (offset v ll d).1 = v - 3 := by unfold offset; rw [ite_eq_left h]
theorem again_same {c d : Prev} {q : Num} (h : (offset q.off q.ll c).1 ≠ 0) : (offset (again c d q) q.ll d).1 = (offset q.off q.ll c).1 := by
  unfold again; dsimp only
  split
  · rw [offset_far (by omega)]; omega
  · next n =>
    by_cases k : 3 < q.off
    · rw [offset_far k, offset_far k]
    · exact (Decidable.not_not.1 fun e => n ⟨by omega, e⟩).symm
theorem resolved_same : ∀ {l : List Num} {c d r : Prev} {n : Nat} {q : List Seq} {left : Nat}, resolve l c n = some (q, r, left) → ∃ r', resolve (resolved c d l) d n = some (q, r', left)
  | [], c, d, r, n, q, left, h => by simp only [resolve, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -, rfl⟩ := h; exact ⟨d, rfl⟩
  | a :: l, c, d, r, n, q, left, h => by
    simp only [resolve] at h; split at h
    · cases h
    · next k =>
      obtain ⟨⟨q', r1, m⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
      have e := again_same (c := c) (d := d) (q := a) fun z => k (.inl z)
      obtain ⟨r', h3⟩ := resolved_same (d := (offset (again c d a) a.ll d).2) h1
      refine ⟨r', ?_⟩
      simp only [resolved, resolve]
      rw [e, ite_eq_right k, h3]; rfl
theorem Makes.resolved {d : Prev} (h : Makes w hist p l a org r) : ∃ r', Makes w hist d (Written.resolved p d l) a org r' := by
  obtain ⟨s, left, rest, o, x, y, z⟩ := h; obtain ⟨r', x⟩ := resolved_same (d := d) x; exact ⟨r', s, left, rest, o, x, y, z⟩
theorem reach_less {window dict m n : Nat} (z : m ≤ n) : reach window dict n ≤ reach window dict m := by unfold reach; split <;> split <;> omega
/-- The repeated offsets behind `l`. -/
def moves (p : Prev) (l : List Num) : Prev := l.foldl (fun p q => (offset q.off q.ll p).2) p
theorem resolve_moves : ∀ {l : List Num} {p r : Prev} {n : Nat} {q : List Seq} {left : Nat}, resolve l p n = some (q, r, left) → r = moves p l
  | [], p, r, n, q, left, h => by simp only [resolve, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
  | a :: l, p, r, n, q, left, h => by
    simp only [resolve] at h; split at h
    · cases h
    · obtain ⟨⟨q', r1, m⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; have := resolve_moves h1; exact this
theorem Makes.moves (h : Makes w hist p l a org r) : r = Written.moves p l := by obtain ⟨_, _, _, _, x, -⟩ := h; exact resolve_moves x
/-! ### One part -/
/-- The first byte of a block has its type. -/
def typed (out : List Nat) : Nat := out.getD 0 0 / 2 % 4
theorem typed_top {last : Bool} {t n : Nat} {x : List Nat} (h : t < 4) : typed (top last t n ++ x) = t := by
  cases last <;> simp [typed, top, le] <;> omega
theorem Block.plain {last h k out l lits} (B : Block last h k out l lits) (n : typed out ≠ 2) : l = [] := by
  cases B with
  | raw => rfl
  | rle => rfl
  | compressed => exact absurd (typed_top (by decide)) n
/-- A part of a block, for a decoder at `a`. The match finder had the repeated offsets `p` in front of it, and the encoder takes the decoder to have `q`: it goes on with what `encode` keeps in `dRep`. -/
theorem part {window dict : Nat} {last popped : Bool} {d e : Thinks} {out lits org : List Nat} {l : List Num} {p q r : Prev} {a : At} (R : d.Right a.keeps) (k : Knows q a.prev)
    (M : Makes (reach window dict (a.hist.length + org.length - dict)) a.hist p l lits org r) (E : Encoded last d e popped out (resolved p q l) lits org) (z : org.length ≤ min window (2 ^ 17)) (s : out.length ≤ org.length + 3) :
    ∃ b, Steps window dict last a out b ∧ b.hist = a.hist ++ org ∧ e.Right b.keeps ∧ Knows (if popped = false ∧ typed out = 2 then moves q (resolved p q l) else q) b.prev := by
  obtain ⟨r1, M1⟩ := M.resolved (d := q)
  have w := limits _ _ _ _ _ _ _ _ out M1 z s
  rcases E with ⟨rfl, C⟩ | ⟨c, C⟩ <;> obtain ⟨h, B, g⟩ := C _ R
  · obtain ⟨r2, M2, k2⟩ := assumed _ _ _ _ _ _ _ _ k M1
    refine ⟨_, .one B w.1 M2, rfl, g, ?_⟩
    split
    · rw [← M1.moves]; exact k2
    · next n => have e := B.plain (fun t => n ⟨rfl, t⟩); rw [M2.moves, e]; exact k
  · refine ⟨_, .one B w.2 makes_nil, rfl, g, ?_⟩
    rw [ite_eq_right]; · exact k
    rintro ⟨n, t⟩
    rcases c with c | ⟨v, n, rfl⟩
    · rw [n] at c; cases c
    · rw [typed_top (by decide)] at t; exact absurd t (by decide)
/-! ### All of them -/
/-- Where a decoder is behind the first parts, which are `out`: `c` and `q` are `cRep` and `dRep`, and `l`, `lits` and `org` are what is left. -/
structure Along (window dict : Nat) (e : Thinks) (c q : Prev) (l : List Num) (lits org0 org out : List Nat) (a b : At) : Prop where
  steps : out = [] ∧ b = a ∨ Steps window dict false a out b
  right : e.Right b.keeps
  knows : Knows q b.prev
  makes : ∃ r, Makes (reach window dict (b.hist.length + org.length - dict)) b.hist c l lits org r
  whole : b.hist ++ org = a.hist ++ org0
theorem steps_more {window dict : Nat} {last : Bool} {a b c : At} {x y : List Nat} (h : x = [] ∧ b = a ∨ Steps window dict false a x b) (s : Steps window dict last b y c) : Steps window dict last a (x ++ y) c := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact s
  · exact .more h s
theorem Along.next {window dict : Nat} {popped : Bool} {d e : Thinks} {out new lits1 lits2 org0 org : List Nat} {l1 l2 : List Num} {c q : Prev} {a b : At} (A : Along window dict d c q (l1 ++ l2) (lits1 ++ lits2) org0 org out a b)
    (n : (l1.map (·.ll)).sum = lits1.length) {k : Nat} (hk : k = lits1.length + (l1.map (·.ml)).sum) (E : Encoded false d e popped new (resolved c q l1) lits1 (org.take k)) (z : org.length ≤ min window (2 ^ 17)) (s : new.length ≤ (org.take k).length + 3) :
    ∃ b', Along window dict e (moves c l1) (if popped = false ∧ typed new = 2 then moves q (resolved c q l1) else q) l2 lits2 org0 (org.drop k) (out ++ new) a b' := by
  subst hk
  obtain ⟨r, M⟩ := A.makes
  obtain ⟨r1, h1, M1, M2⟩ := M.cut n
  have t : (org.take (lits1.length + (l1.map (·.ml)).sum)).length = lits1.length + (l1.map (·.ml)).sum := by rw [List.length_take]; omega
  obtain ⟨b', S, h, g, k⟩ := part A.right A.knows (M1.wider (reach_less (by rw [t]; omega))) E (by omega) s
  refine ⟨b', .inr (steps_more A.steps S), g, k, ⟨r, ?_⟩, by rw [h, List.append_assoc, List.take_append_drop]; exact A.whole⟩
  rw [h, ← M1.moves]
  have : (b.hist ++ org.take (lits1.length + (l1.map (·.ml)).sum)).length + (org.drop (lits1.length + (l1.map (·.ml)).sum)).length = b.hist.length + org.length := by
    rw [List.length_append, t, List.length_drop]; omega
  rw [this]; exact M2
theorem Along.last {window dict : Nat} {popped last : Bool} {d e : Thinks} {out new lits org0 org : List Nat} {l : List Num} {c q : Prev} {a b : At} (A : Along window dict d c q l lits org0 org out a b)
    (E : Encoded last d e popped new (resolved c q l) lits org) (z : org.length ≤ min window (2 ^ 17)) (s : new.length ≤ org.length + 3) : ∃ b', Steps window dict last a (out ++ new) b' ∧ b'.hist = a.hist ++ org0 ∧ e.Right b'.keeps := by
  obtain ⟨r, M⟩ := A.makes
  obtain ⟨b', S, h, g, -⟩ := part A.right A.knows M E z s
  exact ⟨b', steps_more A.steps S, h.trans A.whole, g⟩
/-! ### One sequence more -/
theorem moves_append {p : Prev} {l1 l2 : List Num} : moves p (l1 ++ l2) = moves (moves p l1) l2 := List.foldl_append
theorem resolved_append : ∀ {l1 l2 : List Num} {c d : Prev}, resolved c d (l1 ++ l2) = resolved c d l1 ++ resolved (moves c l1) (moves d (resolved c d l1)) l2
  | [], _, _, _ => rfl
  | q :: l1, l2, c, d => by simp only [List.cons_append, resolved]; rw [resolved_append]; rfl
/-- The first sequences of `old` are `new` now. Behind them, `c2` and `d2` are the repeated offsets of the match finder and of the decoder, which began with `c` and `d`. -/
def Settled (old new : List Num) (c d c2 d2 : Prev) : Prop := new = resolved c d old ∧ c2 = moves c old ∧ d2 = moves d new ∧ Small new
theorem Settled.none {c d : Prev} : Settled [] [] c d c d := ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
theorem Settled.step {old new : List Num} {c d c2 d2 : Prev} {q : Num} (S : Settled old new c d c2 d2) (s : 1 ≤ again c2 d2 q ∧ again c2 d2 q < 2 ^ 31) :
    Settled (old ++ [q]) (new ++ [{ q with off := again c2 d2 q }]) c d (offset q.off q.ll c2).2 (offset (again c2 d2 q) q.ll d2).2 := by
  obtain ⟨rfl, rfl, rfl, m⟩ := S
  refine ⟨by rw [resolved_append]; rfl, by rw [moves_append]; rfl, by rw [moves_append]; rfl, fun x h => ?_⟩
  rcases List.mem_append.1 h with h | h
  · exact m x h
  · rw [List.mem_singleton.1 h]; exact s
/-- Each sequence has an offset. -/
theorem resolve_some {l1 l2 : List Num} {q : Num} {p : Prev} {n : Nat} {x} (h : resolve (l1 ++ q :: l2) p n = some x) : (offset q.off q.ll (moves p l1)).1 ≠ 0 := by
  rw [resolve_append] at h
  obtain ⟨⟨q1, r1, n1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := resolve_moves h1
  obtain ⟨y, h3, -⟩ := Option.map_eq_some_iff.1 h2
  intro z; simp only [resolve] at h3; rw [ite_eq_left (.inl z)] at h3; cases h3
/-- Only whether there are literals matters. -/
theorem offset_lits {v ll : Nat} {r : Prev} {b : Bool} (h : b = true ↔ ll = 0) : offset v (if b then 0 else 1) r = offset v ll r := by
  cases b
  · have h : ll ≠ 0 := fun e => by cases h.2 e
    simp [offset, h]
  · have h : ll = 0 := h.1 rfl
    simp [offset, h]
/-- Each repeated offset is far below `2 ^ 31`, so that its number has a code. -/
def Close (r : Prev) : Prop := r.r1 + 3 < 2 ^ 31 ∧ r.r2 + 3 < 2 ^ 31 ∧ r.r3 + 3 < 2 ^ 31
theorem Close.offset {r : Prev} {v ll : Nat} (h : Close r) (z : v < 2 ^ 31) : (offset v ll r).1 + 3 < 2 ^ 31 ∧ Close (offset v ll r).2 := by
  obtain ⟨a, b, c⟩ := h
  unfold Seq.offset
  split
  · exact ⟨by dsimp only; omega, by dsimp only; omega, a, b⟩
  · split <;> exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
theorem Close.again {c d : Prev} {q : Num} (h : Close c) (z : 1 ≤ q.off ∧ q.off < 2 ^ 31) : 1 ≤ again c d q ∧ again c d q < 2 ^ 31 := by
  have := (h.offset (ll := q.ll) z.2).1
  unfold Written.again; dsimp only; split <;> omega
/-! ### How a block is cut -/
/-- The parts have so many literals, sequences and bytes. They are all of `l`, of `lits` literals and of `size` bytes. The literals behind the last sequence are in the last part. -/
def Parted : List (Nat × Nat × Nat) → List Num → Nat → Nat → Prop
  | [], _, _, _ => False
  | [p], l, lits, size => p = (lits, l.length, size) ∧ (l.map (·.ll)).sum ≤ lits ∧ size = lits + (l.map (·.ml)).sum
  | p :: q :: ps, l, lits, size => 1 ≤ p.2.1 ∧ p.2.1 ≤ l.length ∧ p.1 = ((l.take p.2.1).map (·.ll)).sum ∧ p.2.2 = p.1 + ((l.take p.2.1).map (·.ml)).sum ∧ p.1 ≤ lits ∧ p.2.2 ≤ size ∧
      Parted (q :: ps) (l.drop p.2.1) (lits - p.1) (size - p.2.2)
theorem Parted.cons {rest : List (Nat × Nat × Nat)} {l : List Num} {L S n : Nat} (h : Parted rest (l.drop n) L S) (h1 : 1 ≤ n) (h2 : n ≤ l.length) :
    Parted ((((l.take n).map (·.ll)).sum, n, ((l.take n).map (·.ll)).sum + ((l.take n).map (·.ml)).sum) :: rest) l (((l.take n).map (·.ll)).sum + L) (((l.take n).map (·.ll)).sum + ((l.take n).map (·.ml)).sum + S) := by
  cases rest with
  | nil => exact h.elim
  | cons q ps =>
    refine ⟨h1, h2, rfl, rfl, by omega, by dsimp only; omega, ?_⟩
    dsimp only; rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; exact h
/-! ### From one part to the next -/
/-- `out` is all of the block, for each decoder that the encoder was right about, and it is right about that decoder again. -/
def Finished (last : Bool) (d e : Thinks) (p : Prev) (l : List Num) (lits org out : List Nat) : Prop := ∀ (window dict : Nat) (a : At), d.Right a.keeps → Knows p a.prev →
  (∃ r, Makes (reach window dict (a.hist.length + org.length - dict)) a.hist p l lits org r) → org.length ≤ min window (2 ^ 17) → ∃ b, Steps window dict last a out b ∧ b.hist = a.hist ++ org ∧ e.Right b.keeps
/-- `out` is the parts with the first `s` sequences, `m` literals and `n` bytes. For some decoder, the others make the rest of the block. -/
structure Going (d e : Thinks) (p c q : Prev) (l : List Num) (lits org : List Nat) (s m n : Nat) (out : List Nat) : Prop where
  left : ∃ w hist r, Makes w hist c (l.drop s) (lits.drop m) (org.drop n) r
  on : ∀ (window dict : Nat) (a : At), d.Right a.keeps → Knows p a.prev → (∃ r, Makes (reach window dict (a.hist.length + org.length - dict)) a.hist p l lits org r) → org.length ≤ min window (2 ^ 17) →
    ∃ b, Along window dict e c q (l.drop s) (lits.drop m) org (org.drop n) out a b
variable {d e e' : Thinks} {p c q : Prev} {l : List Num} {lits org out new : List Nat} {s m n k i j : Nat} {fin popped : Bool}
theorem Going.none (h : ∃ w hist r, Makes w hist p l lits org r) : Going d d p p p l lits org 0 0 0 [] :=
  ⟨h, fun _ _ a R K M _ => ⟨a, .inl ⟨rfl, rfl⟩, R, K, M, rfl⟩⟩
theorem Going.next (G : Going d e p c q l lits org s m n out) (hj : (((l.drop s).take k).map (·.ll)).sum = j) (hj' : j ≤ (lits.drop m).length) (hi : i = j + (((l.drop s).take k).map (·.ml)).sum)
    (E : Encoded false e e' popped new (resolved c q ((l.drop s).take k)) ((lits.drop m).take j) ((org.drop n).take i)) (z : new.length ≤ ((org.drop n).take i).length + 3) :
    Going d e' p (moves c ((l.drop s).take k)) (if popped = false ∧ typed new = 2 then moves q (resolved c q ((l.drop s).take k)) else q) l lits org (s + k) (m + j) (n + i) (out ++ new) := by
  have t : ((lits.drop m).take j).length = j := by rw [List.length_take]; omega
  obtain ⟨⟨w, hist, r, M⟩, on⟩ := G
  constructor
  · rw [← List.take_append_drop k (l.drop s), ← List.take_append_drop j (lits.drop m)] at M
    obtain ⟨r1, h1, M1, M2⟩ := M.cut (by rw [t]; exact hj)
    rw [M1.moves] at M2
    rw [t, ← hi, List.drop_drop, List.drop_drop, List.drop_drop] at M2
    exact ⟨w, _, r, M2⟩
  · intro window dict a R K M' z'
    obtain ⟨b, A⟩ := on window dict a R K M' z'
    have A' : Along window dict e c q ((l.drop s).take k ++ (l.drop s).drop k) ((lits.drop m).take j ++ (lits.drop m).drop j) org (org.drop n) out a b := by rw [List.take_append_drop, List.take_append_drop]; exact A
    obtain ⟨b', B⟩ := A'.next (k := i) (by rw [t]; exact hj) (by rw [t]; exact hi) E (by rw [List.length_drop]; omega) z
    rw [List.drop_drop, List.drop_drop, List.drop_drop] at B
    exact ⟨b', B⟩
theorem Going.last (G : Going d e p c q l lits org s m n out) (E : Encoded fin e e' popped new (resolved c q (l.drop s)) (lits.drop m) (org.drop n)) (z : new.length ≤ (org.drop n).length + 3) :
    Finished fin d e' p l lits org (out ++ new) := fun window dict a R K M z' => by
  obtain ⟨b, A⟩ := G.on window dict a R K M z'
  exact A.last E (by rw [List.length_drop]; omega) z
theorem resolved_self : ∀ {l : List Num} {p : Prev}, resolved p p l = l
  | [], _ => rfl
  | x :: l, p => by
    have e : again p p x = x.off := by unfold again; dsimp only; rw [ite_eq_right (by simp)]
    simp only [resolved, e]; rw [resolved_self]
/-- The block as one part. -/
theorem Encoded.finished (E : Encoded fin d e popped out l lits org) (z : out.length ≤ org.length + 3) : Finished fin d e p l lits org out := fun window dict a R K ⟨r, M⟩ z' => by
  obtain ⟨b, S, h, g, -⟩ := part (q := p) (p := p) R K M (by rw [resolved_self]; exact E) z' z
  exact ⟨b, S, h, g⟩
/-- What was thought before is enough. -/
theorem Finished.before {d' : Thinks} (F : Finished fin d e p l lits org out) (h : ∀ x, d'.Right x → d.Right x) : Finished fin d' e p l lits org out := fun w dict a R => F w dict a (h _ R)
theorem Finished.splits (F : Finished fin d e p l lits org out) (z : out.length ≤ org.length + 3) (w : e.lit.Waits e.dict) {window dict : Nat} : Splits window dict fin d e p l lits org out :=
  fun _ _ => ⟨w, z, fun a R K M z' => F window dict a R K M z'⟩
/-- There is a decoder that the encoder is right about, so a block has a header. -/
theorem Thinks.someone (d : Thinks) : ∃ h, d.Right h :=
  ⟨⟨some ((d.lit.standing d.dict).lens, (d.lit.standing d.dict).L), d.tables⟩, .inr rfl, fun _ _ h => h⟩
theorem Block.long {h h' : Keeps} (B : Block fin h h' out l lits) : 3 ≤ out.length := by
  cases B <;> simp only [List.length_append, top, le_length] <;> omega
theorem Encoded.long (E : Encoded fin d e popped out l lits org) : 3 ≤ out.length := by
  obtain ⟨h, R⟩ := d.someone
  rcases E with ⟨-, C⟩ | ⟨-, C⟩ <;> obtain ⟨_, B, -⟩ := C h R <;> exact B.long
theorem Parted.few : ∀ {x : List (Nat × Nat × Nat)} {l : List Num} {L S : Nat}, Parted x l L S → 1 ≤ x.length ∧ x.length ≤ l.length + 1
  | [], _, _, _, h => h.elim
  | [_], _, _, _, _ => ⟨by simp, by simp⟩
  | _ :: y :: x, l, L, S, h => by have := h.2.2.2.2.2.2.few; have := h.1; have := h.2.1; simp only [List.length_cons, List.length_drop] at *; omega
end Zstd.Written
