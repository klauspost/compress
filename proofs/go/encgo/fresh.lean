import encgo.encgo_gen
import encgo.lemmass
import encgo.loads
import encgo.bits
import encgo.ctable
/-! `newDictSeqEncoder`: the encoder for a table of a dictionary has the table that a decoder has for it. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Written
section
variable {t : Int64} {s : decoded} {d b v : fseEncoder} {x : Slice UInt8}
/-- `probable` for the numbers that `good` takes. -/
def likely (t : Int64) (d : decoded) : Prop := d.norm.data.size = 256 ∧ d.symbolLen.toNat ≤ Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) ∧ d.actualTableLog.toNat ≤ (if Zstd.Dec.part t.toInt.toNat = .off then 8 else 9) ∧ Zstd.Fse.Valid d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat)
theorem codes_le (p : Zstd.Seq.Part) : Zstd.Dec.codes p ≤ 53 := by cases p <;> decide
theorem fresh_valid (P : likely t s) : valid { ({} : fseEncoder) with norm := s.norm, symbolLen := s.symbolLen, actualTableLog := s.actualTableLog } :=
  ⟨P.1, Nat.le_trans P.2.1 (Nat.le_trans (codes_le _) (by decide)), P.2.2.2⟩
/-- What `setBits` needs. -/
theorem fresh_bits (P : likely t s) (n : ¬ (s.symbolLen.toNat : Int) = 0) (S : same d b) (Z : sized b) (A : aside d b) (hd : d.symbolLen = s.symbolLen) (hu : d.useRLE = false) (r : rightList (Zstd.Dec.part t.toInt.toNat) x) :
    (b.ct.symbolTT.data.size : Int) = 256 ∧ 1 ≤ (b.symbolLen.toNat : Int) ∧ (b.symbolLen.toNat : Int) ≤ 256 ∧ ((x.data.size : Int) = 0 ∨ (b.symbolLen.toNat : Int) ≤ x.data.size ∧ (¬ b.useRLE = true ∨ (b.rleVal.toNat : Int) < x.data.size)) := by
  have c := codes_le (Zstd.Dec.part t.toInt.toNat)
  have p := P.2.1
  have z := Z.2.2
  have u : b.useRLE = false := A.2.2.2.1.trans hu
  rw [S.1, hd]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases r.1 with q | q
  · left; omega
  · right; exact ⟨by omega, .inl (by rw [u]; decide)⟩
/-- After `buildCTable` and `setBits`. -/
theorem fresh_good (P : likely t s) (n : ¬ (s.symbolLen.toNat : Int) = 0) (S : same d b) (Z : sized b) (E : encodes b) (A : aside d b) (hn : d.norm = s.norm) (hd : d.symbolLen = s.symbolLen) (hl : d.actualTableLog = s.actualTableLog) (hu : d.useRLE = false)
    (O : otherwise b v) (X : extras b v x) (r : rightList (Zstd.Dec.part t.toInt.toNat) x) : (v.norm.data.size : Int) = 256 ∧ good t v ∧ carried s v := by
  obtain ⟨o1, o2, o3⟩ := O
  have u : b.useRLE = false := A.2.2.2.1.trans hu
  have vu : v.useRLE = false := by rw [o1]; exact u
  have vn : v.norm = s.norm := by rw [o1]; exact S.2.2.trans hn
  have vl : v.symbolLen = s.symbolLen := by rw [o1]; exact S.1.trans hd
  have va : v.actualTableLog = s.actualTableLog := by rw [o1]; exact S.2.1.trans hl
  have vs : v.ct.stateTable = b.ct.stateTable := by rw [o1]
  have F : (tb b).For b.actualTableLog.toNat ((b.norm.data.toList.map (·.toInt)).take b.symbolLen.toNat) := E
  rw [S.2.1.trans hl, S.2.2.trans hn, S.1.trans hd] at F
  have c := codes_le (Zstd.Dec.part t.toInt.toNat)
  have p := P.2.1
  refine ⟨by rw [vn]; exact congrArg Int.ofNat P.1, ⟨vu, by rw [vl]; omega, by rw [vl]; exact p, by rw [va]; exact P.2.2.1, by rw [vs, va, Z.2.1, S.2.1.trans hl], o2.trans Z.2.2, by rw [va, vn, vl]; exact P.2.2.2, ?_, ?_⟩, vn, vl, va⟩
  · show (tb v).For _ _
    rw [va, vn, vl]
    exact for_same F (fun i _ => ⟨by rw [tb_bits, tb_bits, o3], by rw [tb_find, tb_find, o3]⟩) (funext fun i => by rw [tb_next, tb_next, vs])
  · show Explains _ (tb v) (kp v)
    rw [kp_fse vu, va, vn, vl]
    intro i q hi hq
    have hi : i < _ := hi
    rw [List.length_take] at hi
    have il : i < s.symbolLen.toNat := by omega
    rw [tb_extra, X i (by omega), ite_eq_left (.inr ⟨u, by rw [S.1, hd]; exact il⟩)]
    exact r.2 i (by omega) q hq
theorem fresh_probable (h : ¬ decide (s.symbolLen = 0) = true) {p : Prop} (f : ¬ (s.symbolLen.toNat : Int) = 0 → p) : ¬ (s.symbolLen.toNat : Int) = 0 ∧ p :=
  have n : ¬ (s.symbolLen.toNat : Int) = 0 := fun z => h (decide_eq_true (UInt16.toNat_inj.1 (by show _ = 0; omega)))
  ⟨n, f n⟩
theorem fresh_zero {z : Int} {p : Prop} (h : False ∨ z = 0) (n : ¬ z = 0) : p := absurd (h.resolve_left id) n
theorem three_parts {u : tableIndex} (h : (u.toNat : Int) ≤ 2) (n0 : ¬ u = 0) (n2 : ¬ u = 2) : u = 1 := by
  have a : u.toNat ≠ 0 := fun h => n0 (UInt8.toNat_inj.1 h)
  have b : u.toNat ≠ 2 := fun h => n2 (UInt8.toNat_inj.1 h)
  exact UInt8.toNat_inj.1 (by show _ = 1; omega)
theorem fresh_done (P : likely t s) (n : ¬ (s.symbolLen.toNat : Int) = 0) (S : same d b) (Z : sized b) (E : encodes b) (A : aside d b) (hn : d.norm = s.norm) (hd : d.symbolLen = s.symbolLen) (hl : d.actualTableLog = s.actualTableLog) (hu : d.useRLE = false)
    (h1 : d.reUsed = false) (h2 : d.preDefined = false) (O : ¬ b.reUsed = true ∧ ¬ b.preDefined = true → otherwise b v ∧ extras b v x) (r : rightList (Zstd.Dec.part t.toInt.toNat) x) : (v.norm.data.size : Int) = 256 ∧ good t v ∧ carried s v :=
  have o := O ⟨by rw [A.2.2.2.2.2.1, h1]; decide, by rw [A.2.2.2.2.1, h2]; decide⟩
  fresh_good P n S Z E A hn hd hl hu o.1 o.2 r
theorem lk0 (P : probable 0 s) : likely 0 s := P
theorem lk1 (P : probable 1 s) : likely 1 s := P
theorem lk2 (P : probable 2 s) : likely 2 s := P
theorem lkv {u : tableIndex} (h : (u.toNat : Int) ≤ 2) (P : probable u s) : ∃ t, likely t s := ⟨Int64.ofNat u.toNat, by
  have e : (Int64.ofNat u.toNat).toInt.toNat = u.toNat := by rw [Int64.toInt_ofNat_of_lt (by omega)]; rfl
  unfold likely; rw [e]; exact P⟩
theorem st0 (n : (v.norm.data.size : Int) = 256) (g : good 0 v) : suited 0 v := ⟨Int.ofNat_inj.1 n, g⟩
theorem st1 (n : (v.norm.data.size : Int) = 256) (g : good 1 v) : suited 1 v := ⟨Int.ofNat_inj.1 n, g⟩
theorem st2 (n : (v.norm.data.size : Int) = 256) (g : good 2 v) : suited 2 v := ⟨Int.ofNat_inj.1 n, g⟩
end
attribute [local irreducible] good suited probable carried same sized encodes aside otherwise extras valid in
set_option maxHeartbeats 0 in
theorem newDictSeqEncoder.correct : newDictSeqEncoder.spec := by
  intro s t
  rcases s with _ | s
  · vcgen [newDictSeqEncoder]
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals simp_all
  vcgen [newDictSeqEncoder]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int] at *)
  all_goals (try (exact absurd ‹(some _).isNone = true› Bool.false_ne_true))
  all_goals (try (exact absurd ‹none.isSome = true› Bool.false_ne_true))
  all_goals (try (have z := of_decide_eq_true ‹decide (_ = _) = true›; have z := congrArg UInt16.toNat z; exact absurd (Int.ofNat_inj.2 z) (by assumption)))
  all_goals (try (have NP := fresh_probable a! a!; obtain ⟨N, P0⟩ := NP))
  all_goals (try (obtain ⟨_, P⟩ := lkv a! P0; exact fresh_valid P))
  all_goals (try (have T := three_parts a! a! a!; subst T))
  all_goals (try first | have P := lk0 P0 | have P := lk1 P0 | have P := lk2 P0)
  all_goals (try have R := ll_right a! (by first | exact a! | (rw [len_int]; exact a!)))
  all_goals (try have R := ml_right a! (by first | exact a! | (rw [len_int]; exact a!)))
  all_goals (try (have _ : likely 1 _ := P; have R := of_right))
  all_goals (try (have B := fresh_bits P N a! a! a! rfl rfl R; obtain ⟨b1, b2, b3, b4⟩ := B))
  all_goals (try (have G := fresh_done P N a! a! a! a! rfl rfl rfl rfl rfl rfl a! R; obtain ⟨g1, g2, g3⟩ := G))
  all_goals first
    | with_reducible assumption
    | decide
    | omega
    | exact st0 g1 g2
    | exact st1 g1 g2
    | exact st2 g1 g2
    | exact fresh_zero a! N
    | skip
end encgo
