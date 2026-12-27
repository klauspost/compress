import Bridge.FileFacts
import Bridge.OneBlock
import Bridge.WrittenFacts
import Bridge.WeightRead
import Bridge.WeightInput
import Bridge.StreamLoops
/-! `Dictionary`: its tables are usable, its bytes have one meaning, and it isn't empty. It takes a table with one code, as `loadDict` does. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input Zstd.Huff

/-- What `OneFrame` needs of the start. -/
theorem Dictionary.good {id bytes a} (D : Dictionary id bytes a) : a.keeps.Good := by
  obtain ⟨ws, h, L, t, l, c, -, -, -, -, -, a6, -, -⟩ := D
  refine ⟨fun lens L _ => reads_some, fun p L' c' e => ?_⟩
  rw [(a6 p).2.2.2] at e; cases e; exact Probabilities.valid (a6 p).2.2.1
theorem raw_good {content} : (beginsRaw content).keeps.Good := ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

theorem taken_one {inp ws ws' r r' : List Nat} (hb : ∀ b ∈ inp, b < 256) (A : Taken inp ws r) (B : Taken inp ws' r') : ws = ws' ∧ r = r' := by
  obtain ⟨h, tl, u, rfl, c, w, rfl⟩ := A
  obtain ⟨h', tl', u', e, c', w', rfl⟩ := B
  cases e
  obtain ⟨e1, rfl⟩ := weights_one (fun _ b m => hb b (List.mem_cons_of_mem _ (List.mem_of_mem_take m))) w w'
  have ne : ws ≠ [] := by obtain ⟨_, _, m, _⟩ := c; rintro rfl; cases m
  have ne' : ws' ≠ [] := by obtain ⟨_, _, m, _⟩ := c'; rintro rfl; cases m
  rw [← List.dropLast_concat_getLast ne] at c ⊢
  rw [← List.dropLast_concat_getLast ne', ← e1] at c' ⊢
  rw [codes_last c c']; exact ⟨rfl, rfl⟩
theorem prob_one {a b x y : List Nat} {L L' : Nat} {c c' : List Int} (hb : ∀ v ∈ a ++ x, v < 256) (A : Probabilities a L c a.length) (B : Probabilities b L' c' b.length) (e : a ++ x = b ++ y) : L = L' ∧ c = c' ∧ x = y := by
  have q := B.more (z := y); rw [← e] at q
  obtain ⟨rfl, rfl, n⟩ := (A.more (z := x)).one hb q
  exact ⟨rfl, rfl, (List.append_inj e n).2⟩
theorem le4_app {n m : Nat} {x y : List Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (e : le 4 n ++ x = le 4 m ++ y) : n = m ∧ x = y := by
  simp only [le, List.cons_append, List.nil_append, List.cons.injEq] at e
  exact ⟨by omega, e.2.2.2.2⟩
/-- The bytes say which number, and where a decoder begins. -/
theorem Dictionary.one {id id' bytes a a'} (hb : ∀ v ∈ bytes, v < 256) (A : Dictionary id bytes a) (B : Dictionary id' bytes a') : id = id' ∧ a = a' := by
  obtain ⟨ws, h, L, t, l, c, a1, a2, a3, a4, a5, a6, a7, a8⟩ := A
  obtain ⟨ws', h', L', t', l', c', b1, b2, b3, b4, b5, b6, b7, b8⟩ := B
  have e := a8.symm.trans b8
  simp only [List.append_assoc] at e a8 a3 b3
  have e1 := (le4_app (by decide) (by decide) e).2
  obtain ⟨rfl, e2⟩ := le4_app a2 b2 e1
  clear e e1
  have h1 : ∀ v ∈ h ++ (t .off ++ (t .ml ++ (t .ll ++ (le 4 a.prev.r1 ++ (le 4 a.prev.r2 ++ (le 4 a.prev.r3 ++ a.hist)))))), v < 256 := fun v m => hb v (by rw [a8]; exact List.mem_append.2 (.inr (List.mem_append.2 (.inr m))))
  rw [← e2] at b3
  obtain ⟨rfl, e⟩ := taken_one h1 a3 b3
  have h2 := fun v m => h1 v (List.mem_append.2 (.inr m))
  obtain ⟨o1, o2, e⟩ := prob_one h2 (a6 .off).2.2.1 (b6 .off).2.2.1 e
  have h3 := fun v m => h2 v (List.mem_append.2 (.inr m))
  obtain ⟨m1, m2, e⟩ := prob_one h3 (a6 .ml).2.2.1 (b6 .ml).2.2.1 e
  have h4 := fun v m => h3 v (List.mem_append.2 (.inr m))
  obtain ⟨n1, n2, e⟩ := prob_one h4 (a6 .ll).2.2.1 (b6 .ll).2.2.1 e
  obtain ⟨r1, e⟩ := le4_app (a7 _ (by simp)).2.1 (b7 _ (by simp)).2.1 e
  obtain ⟨r2, e⟩ := le4_app (a7 _ (by simp)).2.1 (b7 _ (by simp)).2.1 e
  obtain ⟨r3, eh⟩ := le4_app (a7 _ (by simp)).2.1 (b7 _ (by simp)).2.1 e
  obtain rfl := whole_log a4 b4
  refine ⟨rfl, ?_⟩
  have kt : a.keeps.tables = a'.keeps.tables := by
    funext p; rw [(a6 p).2.2.2, (b6 p).2.2.2]; cases p
    · rw [n1, n2]
    · rw [m1, m2]
    · rw [o1, o2]
  have ks := a5.trans b5.symm
  obtain ⟨⟨_, _⟩, ⟨_, _, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, ⟨_, _, _⟩, _⟩ := a'
  simp only at kt ks r1 r2 r3 eh; subst kt ks r1 r2 r3 eh; rfl

/-! ### Not empty. Both dictionaries are read by `loadDict` and by C zstd 1.5.7. -/
def start (c : List Int) : At := ⟨⟨some ([1, 1], 1), fun _ => some (.fse 5 c)⟩, ⟨1, 1, 1⟩, [97]⟩
def file (t : List Nat) : List Nat := [0x37, 0xa4, 0x30, 0xec, 1, 0, 0, 0, 128, 0x10] ++ (t ++ t ++ t) ++ [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 97]
theorem two_codes : Probabilities [0x10, 0x3f] 5 [16, 16] 2 :=
  ⟨by decide, _, .count (by decide) (by decide) (by decide) (by decide) (.count (by decide) (by decide) (by decide) (by decide) .done), by decide, by decide⟩
theorem one_code : Probabilities [0xf0, 0x03] 5 [32] 2 :=
  ⟨by decide, _, .count (by decide) (by decide) (by decide) (by decide) .done, by decide, by decide⟩
theorem whole11 : Whole 1 [1, 1] := by constructor <;> decide
theorem taken11 {tail : List Nat} : Taken ([128, 0x10] ++ tail) [1, 1] tail :=
  ⟨128, 0x10 :: tail, 1, rfl, ⟨1, whole11, by decide, by decide⟩, by
    have := Weights.direct (h := 128) (inp := 0x10 :: tail) (by decide) (by simp)
    simpa using this, rfl⟩
theorem file_dict {t : List Nat} {c : List Int} (l : t.length = 2) (P : Probabilities t 5 c 2) (h1 : c.length ≤ 31) : Dictionary 1 (file t) (start c) := by
  refine ⟨[1, 1], [128, 0x10], 1, fun _ => t, fun _ => 5, fun _ => c, by decide, by decide, taken11, whole11, rfl, fun p => ⟨by cases p <;> decide, by cases p <;> simp only [codes] <;> omega, by rw [l]; exact P, rfl⟩, by simp [start], ?_⟩
  simp [file, start, le]
theorem not_empty : Dictionary 1 (file [0x10, 0x3f]) (start [16, 16]) := file_dict rfl two_codes (by decide)
/-- `loadDict` and C zstd take these 29 bytes. -/
theorem one_code_taken : Dictionary 1 (file [0xf0, 0x03]) (start [32]) := file_dict rfl one_code (by decide)
/-! ### What `EncodeAll` puts in the header, and frames with a dictionary -/
/-- For every setting that `WithWindowSize` takes and every length, a header says what is `asked`. -/
theorem asked_heads {k id n : Nat} {sum single : Bool} (hk : 10 ≤ k) (hk' : k ≤ 29) (hid : id < 2 ^ 32) (h0 : 0 < n) (hn : n < 2 ^ 64) : ∃ out, Heads (asked (2 ^ k) id sum single n) out := by
  have hd : ∃ d i, DictId d id i := by
    rcases Nat.eq_zero_or_pos id with rfl | p
    · exact ⟨_, _, .none⟩
    · exact ⟨_, _, .four p hid⟩
  obtain ⟨d, i, hd⟩ := hd
  cases single with
  | true =>
    exact ⟨_, true, 3, d, [], i, _, .single, hd, .eight hn, rfl⟩
  | false =>
    have hw : ∃ e, e < 32 ∧ (if n < 2 ^ k then max 1024 (2 ^ (Nat.log2 n + 1)) else 2 ^ k) = 2 ^ (10 + e) + 2 ^ (10 + e) / 8 * 0 := by
      split
      · next c =>
        have l : Nat.log2 n < k := (Nat.log2_lt (by omega)).2 c
        rcases Nat.lt_or_ge (Nat.log2 n) 10 with q | q
        · refine ⟨0, by omega, ?_⟩
          have : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
          simp only [Nat.mul_zero, Nat.add_zero]; omega
        · refine ⟨Nat.log2 n + 1 - 10, by omega, ?_⟩
          have : 2 ^ 10 ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [show 10 + (Nat.log2 n + 1 - 10) = Nat.log2 n + 1 by omega]; simp only [Nat.mul_zero, Nat.add_zero]; omega
      · exact ⟨k - 10, by omega, by rw [show 10 + (k - 10) = k by omega]; simp⟩
    obtain ⟨e, he, hw⟩ := hw
    rcases Nat.lt_or_ge n 256 with q | q
    · refine ⟨_, false, 0, d, [8 * e + 0], i, [], ?_, hd, ?_, rfl⟩
      · show WindowSize false _ (if n < 2 ^ k then _ else _) _; rw [hw]; exact .window he (by decide)
      · have : (asked (2 ^ k) id sum false n).size = none := by simp [asked, q]
        rw [this]; exact .none rfl
    · refine ⟨_, false, 3, d, [8 * e + 0], i, le 8 n, ?_, hd, ?_, rfl⟩
      · show WindowSize false _ (if n < 2 ^ k then _ else _) _; rw [hw]; exact .window he (by decide)
      · have : (asked (2 ^ k) id sum false n).size = some n := by simp [asked]; omega
        rw [this]; exact .eight hn
/-- With a dictionary the bytes alone say what a frame holds: two readers of the same dictionary can't differ. -/
theorem with_dictionary {id id' : Nat} {bytes : List Nat} {a a' : At} {sum : List Nat → Nat} {h h' : Head} {out out' org org' x y : List Nat} (hb : ∀ v ∈ bytes, v < 256) (D : Dictionary id bytes a) (D' : Dictionary id' bytes a')
    (ho : ∀ v ∈ a.hist ++ org ++ org', v < 256) (hv : ∀ v ∈ out, v < 256) (F : Frame sum h a out org) (F' : Frame sum h' a' out' org') (e : out ++ x = out' ++ y) : h' = h ∧ out' = out ∧ org' = org ∧ y = x := by
  obtain ⟨-, rfl⟩ := D.one hb D'
  exact oneFrame sum h h' a out out' org org' x y D.good ho hv F F' e
end Zstd.Written
