import encgo.close
import encgo.lemmas
import zstdgo.count
/-! zstd's `writeCount` writes the probabilities as RFC 8878, 4.1.1, says, behind what is there. It never fails. -/
open Go2Lean Std.WP Bridge Bridge.Writing
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
variable {d : fseEncoder} {old out : Slice UInt8}
theorem headed_code (h : d.useRLE = true) (s : out.data.size = old.data.size + 1) (g : ∀ k : Nat, out.data[k]! = if k = old.data.size then d.rleVal else old.data[k]!) : headed d old out := by
  unfold headed; rw [ite_eq_left h]
  refine List.ext_getElem (by simpa using s) fun k a b => ?_
  have q := g k
  have ha : k < out.data.size := by simpa using a
  rw [List.getElem_append]
  by_cases e : k = old.data.size
  · subst e; simpa [ha] using q
  · have : k < old.data.size := by omega
    rw [ite_eq_right e] at q; simpa [ha, this] using q
theorem headed_none (h : ¬ d.useRLE = true) (g : d.preDefined = true ∨ ¬ d.preDefined = true ∧ ∃ a, d = a ∧ true = a.reUsed) : headed d old old := by
  unfold headed; rw [ite_eq_right h, ite_eq_left (g.imp id fun ⟨_, _, e, f⟩ => by subst e; exact f.symm)]
/-- A table is written if it is not the only code, and the decoder has none. -/
theorem asked {x : Bool} (r : (¬ d.useRLE = true ∧ ¬ d.preDefined = true) ∧ ¬ d.reUsed = true → Table d.norm d.symbolLen d.actualTableLog) (h : ¬ d.useRLE = true)
    (g : d.preDefined = true ∧ x = true ∨ ¬ d.preDefined = true ∧ ∃ a, d = a ∧ x = a.reUsed) (hx : ¬ x = true) : ¬ d.preDefined = true ∧ ¬ d.reUsed = true ∧ Table d.norm d.symbolLen d.actualTableLog := by
  obtain ⟨-, e⟩ | ⟨p, _, rfl, f⟩ := g
  · exact absurd e hx
  · rw [f] at hx; exact ⟨p, hx, r ⟨⟨h, p⟩, hx⟩⟩
theorem headed_table (h : ¬ d.useRLE = true) (g : ¬ d.preDefined = true) (g' : ¬ d.reUsed = true) (t : Tabled d.norm d.symbolLen d.actualTableLog old out) : headed d old out := by
  unfold headed; rw [ite_eq_right h, ite_eq_right (fun x => x.elim g g')]; exact t
theorem start_is (h : start old out) : out.data.toList.take old.data.size = old.data.toList := h
variable {i j k : UInt16} {n m : UInt64} {o : Int64} {l : UInt8} {nm : Slice Int16} {len : UInt16} {most t r : Int16} {prev paid : Bool} {c : UInt32}
/-- Each round reads at least one code. -/
theorem less_past (h : k.toNat < 53) (z : Zeros nm len i j) (e : k = j) : (300 - ((k + 1).toNat : Int)).toNat < (300 - (i.toNat : Int)).toNat := by
  subst e; have := z.1; rw [Writing.next (by omega)]; omega
theorem less_one (h : k.toNat < 53) (e : k = i) : (300 - ((k + 1).toNat : Int)).toNat < (300 - (i.toNat : Int)).toNat := by
  subst e; rw [Writing.next (by omega)]; omega
theorem low_of (h : ¬ 16 < n) : (n.toNat : Int) ≤ 16 := by have := mt UInt64.lt_iff_toNat_lt.2 h; change ¬ 16 < _ at this; omega
theorem flush_left (e : (n - 16).toNat = n.toNat - 16) (h : 16 < n) (h32 : n.toNat ≤ 32) : 1 ≤ ((n - 16).toNat : Int) ∧ ((n - 16).toNat : Int) ≤ 16 := by
  have := UInt64.lt_iff_toNat_lt.1 h; change 16 < _ at this; omega
theorem half_power (h : r < t) (h1 : 1 ≤ r.toInt) (pw : Power t m) : Power (t >>> 1) (m - 1) := (pw.half h h1).1
theorem half_most (h : r < t) (h1 : 1 ≤ r.toInt) (pw : Power t m) : r.toInt < 2 * (t >>> 1).toInt := (pw.half h h1).2.1
theorem half_less (h : r < t) (h1 : 1 ≤ r.toInt) (pw : Power t m) : (t >>> 1).toInt.toNat < t.toInt.toNat := (pw.half h h1).2.2
/-- The two bytes of the zeros fit. -/
theorem zeros_two (w : Waits i j n) (z : Zeros nm len i j) (h3 : ¬ i + 3 ≤ j) (h : At nm len l old i most true false c n out o) (h16 : 16 < n + 2) (T : Table nm len l) : o.toInt.toNat + 2 ≤ out.data.size := last_two h z h3 w h16 T
theorem equal_rfl : equal d d := rfl
set_option Elab.async false
set_option maxErrors 1000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem fseEncoder.writeCount.correct : fseEncoder.writeCount.spec := by
  intro s d
  vcgen +jp [fseEncoder.writeCount]
  all_goals z_dead
  all_goals go_zeta
  · rename_i h _; exact h.1.1
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals z_ret
    all_goals (try z_some)
    all_goals (try simp only [describable, counting, power, zeros, owed, Option.getD_some] at *)
    all_goals z_ptr
    all_goals (try (have P := asked a! a! a! a!; obtain ⟨P1, P2, T⟩ := P))
    all_goals (try
      z_or Zeros o
      z_join
      all_goals first
        | have M := Mid.flush a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! T
        | have M := Mid.stay a! a! a! a! a! a! a! a! a! a! a! a! T
        | have M := Mid.none a! a! a! a! a! a! a! a! a!)
    all_goals (try
      have S := Mid.number (by with_reducible assumption : Mid _ _ _ _ _ _ _ _ _ _) a! a! a! a! a! a! a! T
      z_ands)
    all_goals (try have R := zeros_two a! a! a! a! a! T)
    all_goals (try have R := At.far_two a! a! a! a! T)
    all_goals (try have R := At.two (by with_reducible assumption : At _ _ _ _ (_ + 1) _ _ _ _ _ _ _) T a!)
    all_goals (try (have F := At.flush (by with_reducible assumption : At _ _ _ _ (_ + 1) _ _ _ _ _ _ _) a! a! a! a! T a!; z_ands; have F := flush_left a! a! a!; z_ands))
    all_goals (try (have E := At.done a! T a!; have E' := At.stop a! T a! a! a!; z_ands))
    all_goals (try (have I := At.places a! a!; z_ands))
    all_goals (try (have H := Power.half (by with_reducible assumption) (by with_reducible assumption : _ < _) a!; z_ands))
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals first
      | with_reducible assumption
      | (exfalso; with_reducible contradiction)
      | with_reducible exact At.start T a! (start_is a!)
      | with_reducible exact less_past a! a! a!
      | with_reducible exact less_one a! a!
      | with_reducible exact low_of a!
      | (exfalso; have := UInt16.lt_iff_toNat_lt.1 a!; omega)
      | with_reducible exact half_power a! a! a!
      | with_reducible exact half_less a! a! a!
      | with_reducible exact Power.start T
      | with_reducible exact T.tops_le.1
      | with_reducible exact T.tops_le.2
      | with_reducible exact Zeros.none a! T
      | with_reducible exact Zeros.next a! a! a! T a!
      | with_reducible exact Zeros.less a! a! a! T
      | with_reducible exact (Zeros.index a! a! a! T).1
      | with_reducible exact (Zeros.index a! a! a! T).2
      | with_reducible exact Zeros.after a! T (by decide) a!
      | with_reducible exact At.far a! rfl a! a! a! a! T a! a! a! a!
      | with_reducible exact Waits.of a! T a! a! a!
      | with_reducible exact (At.three a! a! a! a! T).1
      | with_reducible exact (At.three a! a! a! a! T).2
      | with_reducible exact (Mid.index a! a! T).1
      | with_reducible exact (Mid.index a! a! T).2
      | with_reducible exact headed_table a! P1 P2 (Tabled.of a! T a! a! a! a! a! a! a! a! a!)
      | with_reducible exact Zeros.less_on a! T (by decide) (by decide) a!
      | with_reducible exact headed_code a! a! a!
      | with_reducible exact headed_none a! a!
      | with_reducible exact equal_rfl
      | (rw [T.head]; have := T.head_le; c_num)
      | c_num
      | (exfalso; c_num)
      | exact half_most a! a! a!
      | skip
go_spec fseEncoder.writeCount.correct
end encgo
