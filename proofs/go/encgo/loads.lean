import encgo.frame
import Bridge.WholeFacts
/-! What an encoder takes from a dictionary. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace encgo
section
variable {T T' : Zstd.Enc.Table} {L : Nat} {c : List Int} {t : Int64} {d e s : fseEncoder} {x : Slice symbolTransform} {n : Int64}
/-- Only the codes that there are matter. -/
theorem for_same (F : T.For L c) (h : ∀ i, i < c.length → T'.bits i = T.bits i ∧ T'.find i = T.find i) (n : T'.next = T.next) : T'.For L c := by
  refine ⟨fun i s hi z a b => ?_, fun i hi z => ?_⟩
  · have := F.1 i s hi z a b
    simp only [Zstd.Enc.Table.out, Zstd.Enc.Table.place, Zstd.Enc.Table.step] at this ⊢
    rw [(h i hi).1, (h i hi).2, n]; exact this
  · have := F.2 i hi z
    simp only [Zstd.Enc.Table.lead, Zstd.Enc.Table.first] at this ⊢
    rw [(h i hi).1, (h i hi).2, n]; exact this
theorem taken_none {a b : Slice symbolTransform} : taken a b 0 := fun k h => absurd h (by show ¬ (k : Int) < 0; omega)
theorem taken_step {i : Int64} {a b b' : Slice symbolTransform} (K : taken a b i) (h0 : 0 ≤ i.toInt) (h : (i + 1).toInt = i.toInt + 1) (g : ∀ k : Nat, b'.data[k]! = if k = i.toInt.toNat then a.data[i.toInt.toNat]! else b.data[k]!) : taken a b' (i + 1) := fun k hk => by
  rw [g k]; by_cases c : k = i.toInt.toNat
  · rw [ite_eq_left c, c]
  · rw [ite_eq_right c]; exact K k (by omega)
/-- The copy has the table of the dictionary. -/
theorem good_seed (G : good t s) (K : taken s.ct.symbolTT x n) (hn : ¬ n.toInt < s.symbolLen.toNat) (z : (x.data.size : Int) = s.ct.symbolTT.data.size) (hs : e.ct.stateTable = s.ct.stateTable) (hx : e.ct.symbolTT = x) (u : e.useRLE = false) (l : e.symbolLen = s.symbolLen)
    (a : e.actualTableLog = s.actualTableLog) (m : e.norm = s.norm) : good t e := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := G
  have F : (tb s).For s.actualTableLog.toNat ((s.norm.data.toList.map (·.toInt)).take s.symbolLen.toNat) := g8
  have X : Explains _ (tb s) (kp s) := g9
  have len : ((s.norm.data.toList.map (·.toInt)).take s.symbolLen.toNat).length ≤ s.symbolLen.toNat := by rw [List.length_take]; omega
  have q : ∀ i, i < ((s.norm.data.toList.map (·.toInt)).take s.symbolLen.toNat).length → e.ct.symbolTT.data[i]! = s.ct.symbolTT.data[i]! := fun i hi => by rw [hx]; exact K i (by omega)
  have k : kp e = kp s := by rw [kp_fse u, kp_fse g1, l, a, m]
  refine ⟨u, by rw [l]; exact g2, by rw [l]; exact g3, by rw [a]; exact g4, by rw [hs, a]; exact g5, by rw [hx]; omega, by rw [a, m, l]; exact g7, ?_, ?_⟩
  · show (tb e).For _ _
    rw [a, m, l]
    exact for_same F (fun i hi => ⟨by rw [tb_bits, tb_bits, q i hi], by rw [tb_find, tb_find, q i hi]⟩) (funext fun i => by rw [tb_next, tb_next, hs])
  · show Explains _ (tb e) (kp e)
    rw [k]; intro i r hi hr
    rw [← X i r hi hr, tb_extra, tb_extra, q i (by rw [kp_fse g1] at hi; exact hi)]
theorem good_len (G : good t s) : s.symbolLen.toNat ≤ 256 ∧ s.ct.symbolTT.data.size = 256 := ⟨Nat.le_trans G.2.2.1 (by cases Zstd.Dec.part t.toInt.toNat <;> decide), G.2.2.2.2.2.1⟩
theorem previous_seed (P : previous t d) (G : good t e) (n : (e.norm.data.size : Int) = 256) (r : e.reUsed = true) (p : e.preDefined = false) (c : e.count = d.count) : previous t e :=
  ⟨⟨by omega, .inr (.inr ⟨r, G⟩)⟩, p, by rw [c]; exact P.2.2.1, by have := G.2.2.2.1; split at this <;> omega⟩
theorem seeded_some (G : good t s) (u : e.useRLE = false) (l : e.symbolLen = s.symbolLen) (a : e.actualTableLog = s.actualTableLog) (m : e.norm = s.norm) : seeded e (some s) := by
  unfold seeded; rw [u, l, a, m]; show _ = ite _ _ _; rw [G.1]
theorem seeded_none (z : d.symbolLen = 0) : seeded d none := by unfold seeded; rw [ite_eq_left (.inr z)]; rfl
end
attribute [local irreducible] good previous seeded taken in
set_option maxHeartbeats 0 in
theorem seed.correct : seed.spec := by
  intro t d s
  rcases d with _ | d
  · exact of_false (by simp)
  rcases s with _ | s
  · vcgen [seed]
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals first | assumption | exact seeded_none (d := d) (UInt16.toNat_inj.1 (by show _ = 0; omega)) | (exfalso; simp_all; done)
  vcgen [seed]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int, Int64.lt_iff_toInt_lt] at *)
  all_goals (try (exact absurd ‹(some s).isNone = true› Bool.false_ne_true))
  all_goals (try have gl := good_len a!)
  all_goals (try simp only [conv16_i] at *)
  all_goals have o0 : Int64.toInt 0 = 0 := rfl
  all_goals (try have ni := add_ok (a := i) (b := 1) ⟨by omega, by omega, by decide, by decide⟩)
  all_goals (try rw [show Int64.toInt 1 = 1 from rfl] at ni)
  all_goals first
    | with_reducible assumption
    | exact Option.some_ne_none _
    | (rw [ni]; omega)
    | exact taken_step a! (by omega) ni a!
    | exact seeded_some a! rfl rfl rfl rfl
    | exact taken_none
    | omega
    | skip
  case vc28 =>
    have G : good t _ := a!
    have K : taken _ _ i := a!
    have P : previous t _ := a!
    exact previous_seed P (good_seed G K (by omega) (by omega) rfl rfl rfl rfl rfl rfl) (by assumption) rfl rfl rfl
go_spec seed.correct
theorem swapped_none {c p c1 p1 : fseEncoder} (h : swapped 0 c p c1 p1) : c1 = c ∧ p1 = { p with symbolLen := 0 } := by
  unfold swapped at h; rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h; exact h
theorem previous_empty {t : Int64} {p : fseEncoder} (P : previous t p) : previous t { p with symbolLen := 0 } := ⟨⟨P.1.1, .inr (.inl rfl)⟩, P.2.1, P.2.2.1, P.2.2.2⟩
theorem swapped_blank {c p c1 p1 : fseEncoder} (h : swapped 0 c p c1 p1) (B : blank c) : blank c1 := by rw [(swapped_none h).1]; exact B
theorem swapped_previous {t : Int64} {c p c1 p1 : fseEncoder} (h : swapped 0 c p c1 p1) (P : previous t p) : previous t p1 := by rw [(swapped_none h).2]; exact previous_empty P
theorem swapped_len {c p c1 p1 : fseEncoder} (h : swapped 0 c p c1 p1) : p1.symbolLen = 0 := by rw [(swapped_none h).2]
theorem waits_reuse {S : huff0Scratch} {d : Option huff0Scratch} : waits { S with Reuse := 2 } d false := fun _ => rfl
theorem kpo_none {d : fseEncoder} (h : d.symbolLen = 0) : kpo d = none := ite_eq_left (.inr h)
/-- Without a dictionary, the encoder has no table. -/
theorem begun_none {S : huff0Scratch} {l f m : fseEncoder} (hl : l.symbolLen = 0) (hf : f.symbolLen = 0) (hm : m.symbolLen = 0) : begun none { S with Reuse := 2 } none l f m := fun a _ => by
  refine ⟨.inl rfl, fun p k h => ?_⟩
  have H : ∀ {d : fseEncoder}, d.symbolLen = 0 → kpo d = some k → False := fun z h => by rw [kpo_none z] at h; cases h
  cases p <;> first | exact (H hl h).elim | exact (H hf h).elim | exact (H hm h).elim
theorem unused_same {d e : Option huff0Scratch} (h1 : d = none ∨ False → e = none) (h2 : ¬ d = none → ¬ e = none ∧ huffEqual (d.getD default) (e.getD default)) : e = d := by
  cases d with
  | none => exact h1 (.inl rfl)
  | some d =>
    obtain ⟨n, h⟩ := h2 (by simp)
    cases e with
    | none => exact absurd rfl n
    | some e => exact congrArg some h
/-- With one, it has those of the dictionary. -/
theorem begun_some {S : huff0Scratch} {d : dict} {e : Option huff0Scratch} {l f m : fseEncoder} (hl : seeded l d.llEnc) (hm : seeded m d.mlEnc) (hf : seeded f d.ofEnc) (he : e = d.litEnc) : begun (some d) { S with Reuse := 2 } e l f m := fun a h => by
  subst he
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨?_, fun p k h => h2 p k ?_⟩
  · cases x : d.litEnc with
    | none => exact .inl rfl
    | some s => exact h1 _ (by show (d.litEnc.map _) = _; rw [x]; rfl)
  · cases p <;> first | exact hl.symm.trans h | exact hf.symm.trans h | exact hm.symm.trans h
theorem loaded_of {d : dict} (L : loaded d) : (¬ d.litEnc = none → huffReady (d.litEnc.getD default)) ∧ (¬ d.llEnc = none → ((d.llEnc.getD default).norm.data.size : Int) = 256 ∧ good 0 (d.llEnc.getD default)) ∧
    (¬ d.ofEnc = none → ((d.ofEnc.getD default).norm.data.size : Int) = 256 ∧ good 1 (d.ofEnc.getD default)) ∧ (¬ d.mlEnc = none → ((d.mlEnc.getD default).norm.data.size : Int) = 256 ∧ good 2 (d.mlEnc.getD default)) := by
  obtain ⟨l1, l2, l3, l4, -⟩ := L
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · cases h : d.litEnc with | none => exact absurd h n | some s => exact l1 s h
  · cases h : d.llEnc with | none => exact absurd h n | some s => exact ⟨Int.ofNat_inj.2 (l2 s h).1, (l2 s h).2⟩
  · cases h : d.ofEnc with | none => exact absurd h n | some s => exact ⟨Int.ofNat_inj.2 (l3 s h).1, (l3 s h).2⟩
  · cases h : d.mlEnc with | none => exact absurd h n | some s => exact ⟨Int.ofNat_inj.2 (l4 s h).1, (l4 s h).2⟩
theorem dict_ready {d : dict} {e : Option huff0Scratch} (L : loaded d) (h1 : d.litEnc = none ∨ False → e = none) (h2 : ¬ d.litEnc = none → ¬ e = none ∧ huffEqual (d.litEnc.getD default) (e.getD default)) (n : ¬ e = none) : huffReady (e.getD default) := by
  have h := unused_same h1 h2; subst h; exact (loaded_of L).1 n
attribute [local irreducible] good previous seeded taken swapped blank huffReady huffEqual waits begun loaded in
set_option maxHeartbeats 0 in
theorem begin.correct : begin.spec := by
  intro b d l lc fc mc lp fp mp
  rcases b with _ | b
  · exact of_false (by simp)
  rcases l with _ | l
  · exact of_false (by simp)
  rcases lc with _ | lc <;> rcases fc with _ | fc <;> rcases mc with _ | mc <;> first | (refine of_false ?_; simp; done) | skip
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  rcases d with _ | d
  all_goals vcgen [begin]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals first
    | with_reducible assumption
    | exact Option.some_ne_none _
    | exact ready_reuse (m := 0) a!
    | exact waits_reuse
    | exact begun_none (swapped_len a!) (swapped_len a!) (swapped_len a!)
    | exact begun_some a! a! a! (unused_same a! a!)
    | (rw [swapped_len a!]; rfl)
    | exact swapped_blank a! a!
    | exact swapped_previous a! a!
    | decide
    | exact ((loaded_of a!).2.1 a!).1
    | exact ((loaded_of a!).2.1 a!).2
    | exact ((loaded_of a!).2.2.1 a!).1
    | exact ((loaded_of a!).2.2.1 a!).2
    | exact ((loaded_of a!).2.2.2 a!).1
    | exact ((loaded_of a!).2.2.2 a!).2
    | exact dict_ready a! a! a! a!
    | (exfalso; simp_all; done)
    | skip
go_spec begin.correct
end encgo
