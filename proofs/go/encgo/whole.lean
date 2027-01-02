import encgo.lemmasp
import encgo.block
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Seq Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
theorem unused.correct : unused.spec := by
  intro d u
  rcases d with _ | d <;> cases u
  all_goals
    vcgen [unused]
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals (simp_all [huffEqual]; done)
section
variable {S E v : huff0Scratch} {k : splitSaved} {lp fp mp x y z : fseEncoder} {sp : blockSplit} {sq s1 s2 : Slice seq} {i : Int64} {o : Slice (Slice UInt32)}
theorem saved_of (h : transferred v S E) (a : equal x lp) (b : equal y fp) (c : equal z mp) : saved { litPrev := E, reuse := S.Reuse, llPrev := x, ofPrev := y, mlPrev := z } S lp fp mp := by
  obtain rfl : x = lp := a; obtain rfl : y = fp := b; obtain rfl : z = mp := c
  have h : hd E = (hd v).transferred (hd S) := h
  have q : (hd E).prev = (hd S).prev := by rw [h]; rfl
  exact ⟨q, rfl, rfl, rfl, rfl⟩
theorem saved_back (h : transferred v k.litPrev E) (a : equal x k.llPrev) (b : equal y k.ofPrev) (c : equal z k.mlPrev) : saved k { E with Reuse := k.reuse } x y z := by
  have h : hd E = (hd v).transferred (hd k.litPrev) := h
  exact ⟨(congrArg Held.prev h).symm, rfl, a.symm, b.symm, c.symm⟩
theorem emptied_of (h : (o.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) : emptied sp { sp with offsets := o } := ⟨rfl, by have : Int64.toInt 0 = 0 := rfl; show o.data.size = 0; omega⟩
theorem conv_at {a : UInt32} : (conv a : Int64).toInt = a.toNat := conv32_i a
theorem putBack_none : putBack sp sq sq 0 := ⟨rfl, fun k _ => .inr ⟨fun j h => absurd h (Nat.not_lt_zero j), rfl⟩⟩
theorem putBack_all (P : putBack sp sq s1 i) (h : (sp.offsets.data.size : Int) ≤ i.toInt) (y : (sp.offsets.data.size : Int) < 1048576) : putBack sp sq s1 1099511627776 := by
  have e : (Int64.toInt 1099511627776).toNat = 1099511627776 := rfl
  obtain ⟨p1, p2⟩ := P
  refine ⟨p1, fun k hk => ?_⟩
  rw [e]
  rcases p2 k hk with ⟨j, j1, j2, j3⟩ | ⟨n, q⟩
  · exact .inl ⟨j, by omega, j2, j3⟩
  · exact .inr ⟨fun j _ j2 => n j (by omega) j2, q⟩
theorem within_at (H : within sp sq) (h0 : 0 ≤ i.toInt) (h : i.toInt < sp.offsets.data.size) : ((sp.offsets.data[i.toInt.toNat]!).data.size : Int) = 2 ∧ (conv ((sp.offsets.data[i.toInt.toNat]!).data[(Int64.toInt 0).toNat]!) : Int64).toInt < sq.data.size ∧ 0 ≤ (conv ((sp.offsets.data[i.toInt.toNat]!).data[(Int64.toInt 0).toNat]!) : Int64).toInt := by
  have h := H i.toInt.toNat (by omega)
  rw [conv_at]; exact ⟨congrArg _ h.1, Int.ofNat_lt.2 h.2, Int.natCast_nonneg _⟩
theorem putBack_step (P : putBack sp sq s1 i) (h0 : 0 ≤ i.toInt) (h : i.toInt < sp.offsets.data.size) (hn : (i + 1).toInt = i.toInt + 1) (z : s2.data.size = s1.data.size)
    (g : ∀ k : Nat, s2.data[k]! = if k = (conv ((sp.offsets.data[i.toInt.toNat]!).data[(Int64.toInt 0).toNat]!) : Int64).toInt.toNat then { s1.data[(conv ((sp.offsets.data[i.toInt.toNat]!).data[(Int64.toInt 0).toNat]!) : Int64).toInt.toNat]! with offset := (sp.offsets.data[i.toInt.toNat]!).data[(Int64.toInt 1).toNat]! } else s1.data[k]!) :
    putBack sp sq s2 (i + 1) := by
  obtain ⟨p1, p2⟩ := P
  rw [conv_at] at g
  have g : ∀ k : Nat, s2.data[k]! = if k = ((sp.offsets.data[i.toInt.toNat]!).data[0]!).toNat then { s1.data[((sp.offsets.data[i.toInt.toNat]!).data[0]!).toNat]! with offset := (sp.offsets.data[i.toInt.toNat]!).data[1]! } else s1.data[k]! := g
  refine ⟨by omega, fun k hk => ?_⟩
  rw [show (i + 1).toInt.toNat = i.toInt.toNat + 1 by omega, g]
  split
  · next e =>
    refine .inl ⟨i.toInt.toNat, by omega, by omega, e.symm, ?_⟩
    rw [← e]
    rcases p2 k hk with ⟨j, -, -, -, q⟩ | ⟨-, q⟩ <;> rw [q]
  · next e =>
    rcases p2 k hk with ⟨j, j1, j2, j3⟩ | ⟨n, q⟩
    · exact .inl ⟨j, by omega, j2, j3⟩
    · refine .inr ⟨fun j j1 j2 => ?_, q⟩
      by_cases f : j = i.toInt.toNat
      · subst f; exact fun x => e x.symm
      · exact n j (by omega) j2
end
go_spec unused.correct
theorem blockSplit.save.correct : blockSplit.save.spec := by
  intro sp kept s lp fp mp
  rcases sp with _ | sp
  · exact of_false (by simp)
  rcases kept with _ | kept
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  vcgen [blockSplit.save]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals have z0 : Int64.toInt 0 = 0 := rfl
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first | with_reducible assumption | exact Option.some_ne_none _ | omega | exact saved_of a! a! a! a! | exact emptied_of a!
go_spec blockSplit.save.correct
theorem blockSplit.restore.correct : blockSplit.restore.spec := by
  intro sp kept sq s lp fp mp
  rcases sp with _ | sp
  · exact of_false (by simp)
  rcases kept with _ | kept
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  vcgen [blockSplit.restore]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals have z0 : Int64.toInt 0 = 0 := rfl
  all_goals have z1 : Int64.toInt 1 = 1 := rfl
  all_goals try simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, len_int] at *
  all_goals try (have nx := inc_ok (k := i) (by omega) (by omega))
  all_goals try (have ww := within_at (i := i) a! a! (by omega); obtain ⟨w1, w2, w3⟩ := ww)
  all_goals first
    | with_reducible assumption
    | exact Option.some_ne_none _
    | omega
    | exact able_ready a!
    | exact ready_reuse (m := 0) (ready_logs a! a! a!)
    | exact saved_back a! a! a! a!
    | exact putBack_none
    | exact putBack_all a! (by omega) a!
    | exact putBack_step a! a! a! nx a! a!
    | skip
go_spec blockSplit.restore.correct
go_spec blockEnc.encodeBlock.correct
section
attribute [local irreducible] parsed ongoing completed leftover rewritten within putBack saved emptied near settled noted followed huffReady huffEqual blank previous standard standing waits blocked made numbered eq equal small
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
set_option maxErrors 100000 in
theorem blockEnc.encodeParts.correct : blockEnc.encodeParts.spec := by
  intro b sp o org lits sq reps raw all s d lc fc mc lp fp mp ls fs ms
  rcases b with _ | b
  · exact of_false (by simp)
  rcases sp with _ | sp
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  rcases lc with _ | lc <;> rcases fc with _ | fc <;> rcases mc with _ | mc <;> first | (refine of_false ?_; simp; done) | skip
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  rcases ls with _ | ls <;> rcases fs with _ | fs <;> rcases ms with _ | ms <;> first | (refine of_false ?_; simp; done) | skip
  vcgen +jp [blockEnc.encodeParts]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals (try exact absurd (a! : (none : Option Err).isSome = true) (by decide))
    all_goals (try (have rn := (a! : _ = none); subst rn))
    all_goals (try simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, len_int, Int.toNat_natCast, forall_const] at *)
    all_goals z_ptr
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals (try first | with_reducible assumption | exact Option.some_ne_none _ | exact huffEqual_rfl | exact eq_rfl | exact equal_rfl | exact fun _ => huffEqual_rfl | exact Iff.trans a! a!)
    all_goals (try (have zp := parsed_size a!))
    all_goals (try (have T := turn_facts a! a! a! a! a! a! zp; obtain ⟨u, v, w, j, k, t, H, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, L, G⟩ := T))
    all_goals (try (have pn := piece_nums a! a! a! t1 t4 t12; obtain ⟨pn, pz, po⟩ := pn))
    all_goals (try have pm := piece_makes G H t10 t1 t2 t3)
    all_goals (try have ol := nb_slice a! a! t3 t6 t14)
    all_goals (try have ll := nb_slice a! a! t2 t5 t13)
    all_goals (try (have ud := unused_dt a! a!; obtain ⟨dx, dr⟩ := ud))
    all_goals (try have ug := or_used a!)
    all_goals (try have uq := or_reps a! a!)
    all_goals (try (have un := near_reps uq a! a! a! a!; obtain ⟨un, uz⟩ := un))
    all_goals (try have hb := hdr_in a!)
    all_goals (try have np := noted_parts a!)
    all_goals (try have ns := noted_size a!)
    all_goals (try have rs := rewritten_parts a!)
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | omega
      | exact rewritten_none (by omega)
      | exact huffEqual_rfl | exact eq_rfl | exact equal_rfl | exact fun _ => huffEqual_rfl
      | exact ongoing_none a!
      | (exfalso; have := leftover_some a!; omega)
      | exact rewritten_all a! (by omega)
      | exact (a! : _ → completed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (by omega)
      | exact followed_some pn a! pm
      | exact piece_made pn a! (by omega) ol ll pm
      | exact dr a! a!
      | exact waits_before a! dx
      | exact waits_after a! dx ug
      | exact Iff.trans a! a!
      | exact rewritten_turn a! a! a! a! t1 t4 t12 (by omega) pz a! a! (len_int sequences_1) (by rw [len_int]; assumption) a! a! (by simp only [len_int, Int.toNat_natCast]; assumption)
      | exact leftover_parts (leftover_next L H (by omega) (by omega) t4 t5 t6) np
      | (have S := step_on G a! H t10 t1 t2 t3 pn a! (by omega) ol ll dx ug (by omega) uq (last_of a! a! a! t10)
         first | exact S.1 _ _ _ (by omega) t4 t5 t6 | exact S.2 (by omega))
      | skip
end
go_spec blockEnc.encodeParts.correct
section
attribute [local irreducible] parsed ongoing completed leftover rewritten within putBack saved emptied near settled noted followed huffReady huffEqual blank previous standard standing waits blocked made numbered eq equal small splits parted measured able
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
set_option maxErrors 100000 in
theorem blockEnc.encode.correct : blockEnc.encode.spec := by
  intro b split sp kept o org lits sq size reps raw all s d lc fc mc lp fp mp ls fs ms
  rcases b with _ | b
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  rcases lc with _ | lc <;> rcases fc with _ | fc <;> rcases mc with _ | mc <;> first | (refine of_false ?_; simp; done) | skip
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  rcases ls with _ | ls <;> rcases fs with _ | fs <;> rcases ms with _ | ms <;> first | (refine of_false ?_; simp; done) | skip
  cases split
  case' true => rcases sp with _ | sp <;> rcases kept with _ | kept <;> first | (refine of_false ?_; simp; done) | skip
  all_goals vcgen [blockEnc.encode]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals (try exact absurd (a! : (none : Option Err).isSome = true) (by decide))
    all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int, Int.toNat_natCast, forall_const, reduceCtorEq, false_implies, true_implies, not_false_eq_true] at *)
    all_goals z_ptr
    all_goals (try first | with_reducible assumption | exact Option.some_ne_none _ | exact huffEqual_rfl | exact eq_rfl | exact equal_rfl | exact fun _ => huffEqual_rfl | exact Iff.trans a! a!)
    all_goals (have mm := made_small a! a!; obtain ⟨m1, m2, m3⟩ := mm)
    all_goals have mz := measured_of a! a! a!
    all_goals (try have N : numbered sq _ := a!)
    all_goals (try have nz := numbered_size N)
    all_goals (try have cu := completed_cut a! (by rw [len_int]; exact a!) a!)
    all_goals (try subst cu)
    all_goals (try have cl := completed_len a!)
    all_goals (try have pz := rewritten_size a!)
    all_goals (try have pa := put_all a! a! N (by omega))
    all_goals (try have es := emptied_size a!)
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals first
      | with_reducible assumption
      | omega
      | exact mz
      | exact able_ready a!
      | exact (a! : ¬ d = none → huffReady (d.getD default)) a!
      | exact made_numbered a! pa
      | exact made_numbered a! N
      | exact parsed_numbered a! N
      | exact small_same N m1
      | exact leftover_all a! a! a!
      | exact splits_blocked a! N a! a!
      | exact splits_blocked a! numbered_rfl a! a!
      | (have o3 : Int64.toInt 3 = 3 := rfl
         have y : _ - _ ≤ org.len + 3 := a!
         have lo := len_int o; have lg := len_int org
         have y := Int64.le_iff_toInt_le.1 y
         rw [sub_less (by omega) (by rw [len_int, len_int]; exact cl), add_ok ⟨by omega, by omega, by omega, by omega⟩, len_int] at y
         first | omega | exact splits_completed a! N rfl a! (by omega))
      | exact rewritten_within a! (by omega)
      | exact waits_saved a! a! a!
      | exact (saved_previous (S := s) a! a!).1 a!
      | exact (saved_previous (S := s) a! a!).2.1 a!
      | exact (saved_previous (S := s) a! a!).2.2 a!
      | exact splits_restored a! a! a! pa a! a!
      | skip
end
go_spec blockEnc.encode.correct
end encgo
