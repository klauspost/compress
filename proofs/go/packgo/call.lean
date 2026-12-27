import packgo.whole
/-! huff0's `Compress1X` and `Compress4X`: what `PackedSpec` says of a call. And what goes between two calls. -/
open Go2Lean Std.WP Bridge Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace packgo
variable {d v w e : Scratch} {src o : Slice UInt8} {four b : Bool} {r : Option Err}
theorem ready_off (h : ready v) : ready { v with canRestore := false } := Pk.Ready.unrestored (show (view v).Ready from h)
theorem refused_of (R : ready v) (h : same { v with canRestore := false } e) (t : 262143 < (src.data.size : Int) ∨ ¬ (e.TableLog.toNat : Int) = 0 ∧ ((e.TableLog.toNat : Int) < 5 ∨ 11 < (e.TableLog.toNat : Int))) :
    refuses four v e src := by
  have R' := ready_off R
  cases h
  refine ⟨(show Pk.Ready _ from R').1, rfl, ?_, rfl⟩
  show 2 ^ 18 ≤ (B src).length ∨ v.TableLog.toNat ≠ 0 ∧ (v.TableLog.toNat < 5 ∨ 11 < v.TableLog.toNat)
  have t : 262143 < (src.data.size : Int) ∨ ¬ (v.TableLog.toNat : Int) = 0 ∧ ((v.TableLog.toNat : Int) < 5 ∨ 11 < (v.TableLog.toNat : Int)) := t
  rw [B_len]; omega
theorem begun_of (h : prepared d w src) : begun w src := h.1
theorem packs_of (P : prepared { v with canRestore := false } w src) (h : packs four w e src o b) : packs four v e src o b := Packs.of_prepared P.2.1 P.2.2.1 h nofun
theorem single_from (P : prepared { v with canRestore := false } w src) (h : single four w e src) : single four v e src := Packs.of_prepared P.2.1 P.2.2.1 h nofun
theorem hard_from (P : prepared { v with canRestore := false } w src) (h : hard four w e src) : hard four v e src := Packs.of_prepared P.2.1 P.2.2.1 h nofun
theorem not_taken (R : ready v) (q : r.isSome = true) (h : ¬ r = none → same { v with canRestore := false } e ∧ (262143 < (src.data.size : Int) ∨ ¬ (e.TableLog.toNat : Int) = 0 ∧ ((e.TableLog.toNat : Int) < 5 ∨ 11 < (e.TableLog.toNat : Int)))) :
    ready e ∧ refuses four v e src := by
  obtain ⟨h, t⟩ := h (Option.isSome_iff_ne_none.1 q)
  refine ⟨?_, refused_of R h t⟩
  have R' := ready_off R; cases h; exact R'
theorem no_other {a b : Prop} (h : (r = none ∨ a) ∨ b) (n : ¬ r = none) (x : ¬ a) (y : ¬ b) : False := by obtain (h | h) | h := h <;> contradiction
theorem logs_call (h : logs { v with canRestore := false } w) (e1 : (e.TableLog.toNat : Int) = w.TableLog.toNat) : logs v e := by
  unfold logs at *; rwa [UInt8.toNat_inj.1 (Int.ofNat_inj.1 e1)]
theorem logs_off (h : logs { v with canRestore := false } e) : logs v e := h
/-- `Compress1X` and `Compress4X` have the same parts. -/
local macro "p_call" s:ident : tactic => `(tactic| (
  all_goals p_state
  all_goals first
    | with_reducible assumption
    | exact absurd (Option.isSome_iff_ne_none.2 (by assumption : ¬ $s = none)) (by assumption)
    | exact ready_off (by assumption)
    | exact (not_taken (four := false) (by assumption) (by assumption) (by assumption)).1
    | exact (not_taken (by assumption) (by assumption) (by assumption)).2
    | exact logs_call (by assumption) (by assumption)
    | exact logs_off (by assumption)
    | exact (no_other (by assumption) (by assumption) (by assumption) (by assumption)).elim
    | (have n := Option.not_isSome_iff_eq_none.1 (by assumption)
       have P := (by assumption : _ = none → prepared _ _ _) n
       clear n
       first
       | exact begun_of P
       | exact packs_of P (by assumption)
       | exact single_from P ((by assumption : _ = true → single _ _ _ _) (by assumption))
       | exact hard_from P ((by assumption : _ = true → hard _ _ _ _) (by assumption)))
    | skip))
theorem Compress1X.correct : Compress1X.spec := by
  intro src s
  vcgen [Compress1X]
  p_call s
go_spec Compress1X.correct
theorem Compress4X.correct : Compress4X.spec := by
  intro src s
  vcgen [Compress4X]
  p_call s
go_spec Compress4X.correct
theorem back (c : v.canRestore = true) : restored v { v with prevTableLog := v.oldTableLog, prevTable := v.oldTable, oldTable := default, canRestore := false } := by
  show _ = Held.restored (view v).held
  unfold Held.restored; rw [ite_eq_left (show (view v).held.restore = true from c)]; rfl
theorem no_back (c : ¬ v.canRestore = true) : restored v v := by
  show _ = Held.restored (view v).held
  unfold Held.restored; rw [ite_eq_right (show ¬ (view v).held.restore = true from c)]
theorem ready_back (R : ready v) (c : v.canRestore = true) : ready { v with prevTableLog := v.oldTableLog, prevTable := v.oldTable, oldTable := default, canRestore := false } := by
  refine ⟨?_, R.2⟩
  have h : (view { v with prevTableLog := v.oldTableLog, prevTable := v.oldTable, oldTable := default, canRestore := false }).held = _ := back c
  show Held.Ready (view _).held
  rw [h]; exact R.1.restored
theorem ready_moved (R : ready v) (S : ready w) : ready { v with prevTableLog := w.prevTableLog, prevTable := w.prevTable, canRestore := false } :=
  ⟨⟨S.1.prev, nofun, R.1.most, R.1.clean⟩, R.2⟩
theorem holds_of (n : ¬ v.Reuse = 2) (h : decide (0 < v.prevTable.len) = true) : holds v := by
  refine ⟨fun q => n (reuse_none.1 q), fun q => ?_⟩
  have h := of_decide_eq_true h
  rw [Int64.lt_iff_toInt_lt, len_int] at h
  have q := congrArg List.length q
  rw [List.length_map, Array.length_toList] at q
  have h : (0 : Int) < v.prevTable.data.size := h
  rw [q] at h; exact absurd h (by decide)
theorem len_of_holds (h : holds v) : decide (0 < v.prevTable.len) = true := by
  refine decide_eq_true ?_
  rw [Int64.lt_iff_toInt_lt, len_int]
  show (0 : Int) < v.prevTable.data.size
  rcases Nat.eq_zero_or_pos v.prevTable.data.size with z | z
  · refine absurd ?_ h.2
    show List.map _ v.prevTable.data.toList = []
    rw [Array.eq_empty_of_size_eq_zero z]; rfl
  · exact Int.ofNat_lt.2 z
theorem len_back (h : holds { v with prevTableLog := v.oldTableLog, prevTable := v.oldTable, oldTable := default, canRestore := false }) : decide (0 < v.oldTable.len) = true := by
  have h := len_of_holds h; exact h
theorem none_back (h : holds { v with prevTableLog := v.oldTableLog, prevTable := v.oldTable, oldTable := default, canRestore := false }) (n : v.Reuse = 2) : False := h.1 (reuse_none.2 n)
theorem Scratch.RestorePrevTable.correct : Scratch.RestorePrevTable.spec := by
  intro s
  vcgen [Scratch.RestorePrevTable]
  all_goals w_ptr s
  all_goals first
    | with_reducible assumption
    | exact len_back (v := s) (by with_reducible assumption)
    | exact len_of_holds (v := s) (by with_reducible assumption)
    | exact none_back (v := s) (by with_reducible assumption) (by assumption)
    | exact (by with_reducible assumption : holds s).1 (reuse_none.2 (by assumption))
    | exact .inl rfl
    | exact ready_back (by assumption) (by assumption)
    | exact back (by assumption)
    | exact no_back (by assumption)
    | exact holds_of (by assumption) (by assumption)
    | skip
go_spec Scratch.RestorePrevTable.correct
theorem Scratch.TransferCTable.correct : Scratch.TransferCTable.spec := by
  intro s src
  vcgen [Scratch.TransferCTable]
  all_goals w_ptr s
  all_goals first
    | with_reducible assumption
    | exact .inl rfl
    | exact ready_moved (by assumption) (by assumption)
    | skip
go_spec Scratch.TransferCTable.correct
end packgo
