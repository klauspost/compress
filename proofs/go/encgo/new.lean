import encgo.fresh
import encgo.file
import zstdgo.lemmast
/-! What a new encoder starts with: the predefined tables and the coders of `blockEnc.init`. With these, `encodeAll` can run. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Written
/-- What `predefProbs` makes, for the numbers `c` that it copies. -/
theorem probs_of {i : UInt8} {z b c : Slice Int16} {n : UInt16} {g : UInt8} (hz : z.data.size = 256) (hb : b.data.size = z.data.size) (h : ∀ k : Nat, k < z.data.size → b.data[k]! = if k < c.data.size then c.data[k]! else z.data[k]!)
    (l : c.data.toList.length ≤ 256) (hn : n.toNat = c.data.toList.length) (hc : c.data.toList.length ≤ Zstd.Dec.codes (Zstd.Dec.part i.toNat)) (hg : g.toNat ≤ (if Zstd.Dec.part i.toNat = .off then 8 else 9))
    (v : Zstd.Fse.Valid g.toNat (c.data.toList.map (·.toInt))) (e : (g.toNat, c.data.toList.map (·.toInt)) = Zstd.Dec.default' (Zstd.Dec.part i.toNat)) :
    probable i { norm := b, symbolLen := n, actualTableLog := g } ∧ usual i { norm := b, symbolLen := n, actualTableLog := g } := by
  have m : (b.data.toList.map (·.toInt)).take n.toNat = c.data.toList.map (·.toInt) := by rw [hn, ← List.map_take, zstdgo.norm_of hz hb h rfl l]
  refine ⟨⟨hb.trans hz, by show n.toNat ≤ _; rw [hn]; exact hc, hg, ?_⟩, ?_⟩
  · show Zstd.Fse.Valid g.toNat ((b.data.toList.map (·.toInt)).take n.toNat); rw [m]; exact v
  · show (g.toNat, (b.data.toList.map (·.toInt)).take n.toNat) = _; rw [m]; exact e
/-- An encoder for these probabilities, once it is marked as predefined. -/
theorem standard_of {t : Int64} {s : decoded} {v : fseEncoder} (u : (s.actualTableLog.toNat, (s.norm.data.toList.map (·.toInt)).take s.symbolLen.toNat) = Zstd.Dec.default' (Zstd.Dec.part t.toInt.toNat))
    (n : (v.norm.data.size : Int) = 256) (g : good t v) (c : carried s v) : standard t { v with preDefined := true } := by
  obtain ⟨c1, c2, c3⟩ := c
  refine ⟨Int.ofNat_inj.1 n, rfl, g, ?_⟩
  show (v.actualTableLog.toNat, (v.norm.data.toList.map (·.toInt)).take v.symbolLen.toNat) = _
  rw [c1, c2, c3]; exact u
theorem standard0 {s : decoded} {v : fseEncoder} (u : usual 0 s) : (v.norm.data.size : Int) = 256 → good 0 v → carried s v → builtin 0 { v with preDefined := true } := standard_of u
theorem builtin0 {v : fseEncoder} (h : builtin 0 v) : standard 0 v := h
theorem standard1 {s : decoded} {v : fseEncoder} (u : usual 1 s) : (v.norm.data.size : Int) = 256 → good 1 v → carried s v → builtin 1 { v with preDefined := true } := standard_of u
theorem builtin1 {v : fseEncoder} (h : builtin 1 v) : standard 1 v := h
theorem standard2 {s : decoded} {v : fseEncoder} (u : usual 2 s) : (v.norm.data.size : Int) = 256 → good 2 v → carried s v → builtin 2 { v with preDefined := true } := standard_of u
theorem builtin2 {v : fseEncoder} (h : builtin 2 v) : standard 2 v := h
attribute [local irreducible] probable usual in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem predefProbs.correct : predefProbs.spec := by
  intro i
  vcgen [predefProbs]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | decide
    | (exact absurd (three_parts a! a! a!) a!)
    | exact (probs_of replicate_size a! a! (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).1
    | exact (probs_of replicate_size a! a! (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).2
    | skip
go_spec predefProbs.correct
attribute [local irreducible] good suited probable usual carried same sized encodes aside otherwise extras valid standard builtin in
set_option maxHeartbeats 0 in
theorem predefinedEnc.correct : predefinedEnc.spec := by
  intro i
  vcgen [predefinedEnc]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int] at *)
  all_goals (try (exact absurd ‹none.isSome = true› Bool.false_ne_true))
  all_goals (try have N := (a! : ¬ (UInt16.toNat _ : Int) = 0))
  all_goals (try (obtain ⟨_, P⟩ := lkv a! (a! : probable _ _); exact fresh_valid P))
  all_goals (try (have T := three_parts a! a! a!; subst T))
  all_goals (try first | have P := lk0 a! | have P := lk1 a! | have P := lk2 a!)
  all_goals (try have R := ll_right a! (by first | exact a! | (rw [len_int]; exact a!)))
  all_goals (try have R := ml_right a! (by first | exact a! | (rw [len_int]; exact a!)))
  all_goals (try (have _ : likely 1 _ := P; have R := of_right))
  all_goals (try (have B := fresh_bits P N a! a! a! rfl rfl R; obtain ⟨b1, b2, b3, b4⟩ := B))
  all_goals (try (have G := fresh_done P N a! a! a! a! rfl rfl rfl rfl rfl rfl a! R; obtain ⟨g1, g2, g3⟩ := G))
  all_goals first
    | with_reducible assumption
    | decide
    | omega
    | exact standard0 a! g1 g2 g3
    | exact standard1 a! g1 g2 g3
    | exact standard2 a! g1 g2 g3
    | skip
go_spec predefinedEnc.correct
set_option maxRecDepth 100000 in
theorem coder_blank : blank {} := ⟨rfl, rfl, rfl, rfl, by decide⟩
set_option maxRecDepth 100000 in
theorem coder_previous (t : Int64) : previous t {} := ⟨⟨rfl, .inr (.inl rfl)⟩, rfl, rfl, by decide⟩
set_option maxRecDepth 100000 in
theorem coder_ready : huffReady ({ WantLogLess := 4 } : huff0Scratch) := ⟨⟨⟨.inl rfl, fun h => absurd h (by decide), rfl, .inr (by decide)⟩, rfl⟩, .inl rfl⟩
set_option maxRecDepth 100000 in
theorem coder_able : able ({} : splitSaved).litPrev := ⟨⟨.inl rfl, fun h => absurd h (by decide), rfl, .inr (by decide)⟩, rfl⟩
theorem newCoders.correct : newCoders.spec := by
  vcgen [newCoders]
  all_goals z_dead
  all_goals go_zeta
  all_goals first
    | exact Option.some_ne_none _
    | exact coder_blank
    | exact coder_previous _
    | exact coder_ready
    | exact absurd rfl ‹¬ (none : Option fseEncoder).isNone = true›
    | skip
go_spec newCoders.correct
theorem pad_first {p q a b : Prop} (h : p → a ∧ (q → b)) (x : p) : a := (h x).1
theorem pad_last {p q a b : Prop} (h : p → a ∧ (q → b)) (x : p) (y : q) : b := (h x).2 y
attribute [local irreducible] good previous blank standard builtin huffReady loaded able eq written nothing wide in
set_option maxHeartbeats 0 in
theorem encodeNew.correct : encodeNew.spec := by
  intro o d f b src dst
  rcases f with _ | f
  · exact of_false (by simp)
  rcases b with _ | b
  · exact of_false (by simp)
  vcgen [encodeNew]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try rename _ → written _ _ _ _ _ ∧ _ => W)
  all_goals first
    | with_reducible assumption
    | exact Option.some_ne_none _
    | exact coder_able
    | decide
    | exact builtin0 a!
    | exact builtin1 a!
    | exact builtin2 a!
    | exact (a! : _ → loaded _) a!
    | exact (a! : _ ∧ _ → eq _ _) (And.intro a! a!)
    | exact (a! : _ ∧ _ → nothing _ _) (And.intro a! a!)
    | exact pad_first W (by with_reducible assumption)
    | exact pad_last W (by with_reducible assumption) (by with_reducible assumption)
    | skip
end encgo
