import encgo.fresh
import Bridge.Load
import Bridge.DictRead
/-! The reader of a dictionary's bytes. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Written
/-- Four bytes that were loaded as one number are its bytes, the lowest first. -/
theorem le_stream {l : List Nat} (hl : ∀ b ∈ l, b < 256) {o v : Nat} (h : o + 4 ≤ l.length) (e : v = Zstd.Huff.stream l / 2 ^ (8 * o) % 2 ^ 32) : le 4 v = (l.drop o).take 4 := by
  have g (i : Nat) (hi : i < 4) : l[o + i]'(by omega) = Zstd.Huff.stream l / 2 ^ (8 * o) / 2 ^ (8 * i) % 256 := by
    have q := Zstd.Huff.stream_byte hl (o + i)
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at q
    exact q.symm
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega)
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := o + 1) (by omega), List.drop_eq_getElem_cons (i := o + 1 + 1) (by omega), List.drop_eq_getElem_cons (i := o + 1 + 1 + 1) (by omega)]
  simp only [List.take_succ_cons, List.take_zero, le]
  generalize Zstd.Huff.stream l / 2 ^ (8 * o) = X at *
  simp only [Nat.add_zero, Nat.add_assoc] at g0 g1 g2 g3 ⊢
  rw [g0, g1, g2, g3, e]
  congr 1; omega
  congr 1; omega
  congr 1; omega
  congr 1; omega
/-- The number that `encoding/binary` reads. -/
theorem le_value {l : List UInt8} (h : l.length = 4) : le 4 (Go2Lean.Binary.valueOf false l) = l.map (·.toNat) := by
  match l, h with
  | [a, b, c, d], _ =>
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
    simp only [Go2Lean.Binary.valueOf, Go2Lean.Binary.leValue, Go2Lean.Binary.beValue, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, le, List.map_cons, List.map_nil, Bool.false_eq_true, ite_false]
    congr 1; omega
    congr 1; omega
    congr 1; omega
    congr 1; omega
theorem left_int {s : Slice UInt8} {o : Int64} (h0 : 0 ≤ o.toInt) (h1 : o.toInt ≤ s.data.size) : (s.len - o).toInt = s.data.size - o.toInt := by
  have l := s.size_lt
  rw [Int64.toInt_sub, len_int, Int.bmod_eq_of_le] <;> omega
theorem step_int {o : Int64} {n : UInt64} {z : Nat} (h0 : 0 ≤ o.toInt) (h1 : o.toInt ≤ z) (h2 : (z : Int) < 4611686018427387904) (h3 : (n.toNat : Int) ≤ 1048576) : ahead o (o + conv n) n := by
  have e : (conv n : Int64).toInt = n.toNat := by
    simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
    rw [Int64.toInt_ofInt, show Int64.size = 18446744073709551616 from rfl, Int.bmod_eq_of_le] <;> omega
  show (o + conv n).toInt = _
  rw [add_ok (by rw [e]; omega), e]
theorem next_int {i r : Int64} (h1 : 1 ≤ i.toInt) (h2 : i.toInt ≤ r.toInt) (h3 : r.toInt < Int64.toInt 4) : (i + 1).toInt = i.toInt + 1 := add_ok (b := 1) (by have : Int64.toInt 4 = 4 := rfl; have : Int64.toInt 1 = 1 := rfl; omega)
theorem word_of {b : byteReader} (I : inside b) (h : 4 ≤ (b.b.data.size : Int) - b.off.toInt) {c d : Slice UInt8} (hc : (c.data.size : Int) = Int64.toInt b.b.len - b.off.toInt ∧ ∀ k : Nat, k < c.data.size → c.data[k]! = b.b.data[b.off.toInt.toNat + k]!)
    (hd : (d.data.size : Int) = Int64.toInt 4 - Int64.toInt 0 ∧ ∀ k : Nat, k < d.data.size → d.data[k]! = c.data[(Int64.toInt 0).toNat + k]!) :
    word b.b b.off ((conv d.data[(Int64.toInt 0).toNat]! : UInt32) ||| (conv d.data[(Int64.toInt 1).toNat]! : UInt32) <<< 8 ||| (conv d.data[(Int64.toInt 2).toNat]! : UInt32) <<< 16 ||| (conv d.data[(Int64.toInt 3).toNat]! : UInt32) <<< 24) := by
  obtain ⟨i0, i1⟩ := I
  have l := hc.1; rw [len_int] at l
  exact le_stream nb_lt (by rw [nb_len]; omega) (word_bytes (by omega) (by omega) hc.2 hd)
set_option maxHeartbeats 0
theorem byteReader.advance.correct : byteReader.advance.spec := by
  intro b n
  rcases b with _ | b
  · exact of_false (by simp)
  vcgen [byteReader.advance]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | (have I : inside _ := a!; exact step_int I.1 I.2 a! a!)
    | exact rfl
    | skip
go_spec byteReader.advance.correct
theorem byteReader.overread.correct : byteReader.overread.spec := by
  intro b
  rcases b with _ | b
  · exact of_false (by simp)
  vcgen [byteReader.overread]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | exact rfl
    | (rw [decide_eq_true_iff, Int64.lt_iff_toInt_lt, len_int])
    | skip
go_spec byteReader.overread.correct
theorem byteReader.remain.correct : byteReader.remain.spec := by
  intro b
  vcgen [byteReader.remain]
  rename_i I
  exact left_int I.1 I.2
go_spec byteReader.remain.correct
theorem byteReader.unread.correct : byteReader.unread.spec := by
  intro b
  vcgen [byteReader.unread]
  all_goals have I : inside b := a!
  all_goals obtain ⟨i0, i1⟩ := I
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int] at *)
  all_goals first
    | exact i0
    | omega
    | skip
  rename_i c h
  obtain ⟨h1, h2⟩ := h
  show c.data.toList = b.b.data.toList.drop _
  refine List.ext_getElem (by rw [List.length_drop, Array.length_toList, Array.length_toList]; omega) fun k a1 a2 => ?_
  have q := h2 k (by simpa using a1)
  have a1 : k < c.data.size := by simpa using a1
  rw [getElem!_pos c.data k a1, getElem!_pos b.b.data _ (by omega)] at q
  simpa using q
go_spec byteReader.unread.correct
theorem byteReader.Uint32.correct : byteReader.Uint32.spec := by
  intro b
  vcgen [byteReader.Uint32]
  all_goals z_dead
  all_goals go_zeta
  all_goals have I : inside b := a!
  all_goals have I' := I
  all_goals obtain ⟨i0, i1⟩ := I'
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, len_int] at *)
  all_goals (try have nx := next_int a! a! a!)
  all_goals (try have lx := left_int (s := b.b) (o := i) (by omega) (by omega))
  all_goals have k0 : Int64.toInt 0 = 0 := rfl
  all_goals have k1 : Int64.toInt 1 = 1 := rfl
  all_goals have k2 : Int64.toInt 2 = 2 := rfl
  all_goals have k3 : Int64.toInt 3 = 3 := rfl
  all_goals have k4 : Int64.toInt 4 = 4 := rfl
  all_goals first
    | with_reducible assumption
    | omega
    | (have W := word_of I (by omega) ⟨by rw [len_int]; assumption, a!⟩ ⟨by assumption, a!⟩; with_reducible exact W)
    | skip
go_spec byteReader.Uint32.correct
go_spec newDictSeqEncoder.correct
theorem not_some {e : Option Err} (h : ¬ e.isSome = true) : e = none := by cases e with | none => rfl | some _ => exact absurd rfl h
theorem ite_there {α} {a : Option α} {x : Int} (h : ¬ a = none) (e : (if ¬ a = none then x else 256) = 256) : x = 256 := by rw [ite_eq_left h] at e; exact e
attribute [local irreducible] probable got inside in
theorem readDec.correct : readDec.spec := by
  intro r i d
  rcases r with _ | r
  · exact of_false (by simp)
  rcases d with _ | d
  · exact of_false (by simp)
  vcgen [readDec]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int] at *)
  all_goals (try (exact absurd ‹none.isSome = true› Bool.false_ne_true))
  all_goals (try (exact absurd ‹Io.errUnexpectedEOF = none› (by decide)))
  all_goals (try (have E := (a! : _ = none → (¬ _ = none ∧ ¬ _ = none) ∧ eq _ _) (not_some a!); obtain ⟨⟨n1, n2⟩, n3⟩ := E))
  all_goals (try (have Q := (a! : _ = none → (((_ ∧ _) ∧ _) ∧ probable _ _) ∧ got _ _ _ _) (not_some a!); obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := Q; have q1 := ite_there n1 q1))
  all_goals first
    | with_reducible assumption
    | exact rfl
    | skip
go_spec readDec.correct
end encgo
