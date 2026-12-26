import Zstd.Fse.Init
/-! The second loop of `buildDtable_asm`: it puts the other symbols in the cells that are left, in the order of `place`. -/
namespace Zstd.Fse
open Zstd.Asm

/-- What this loop leaves as it is. -/
structure K2 (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (s : St) : Prop extends Com W L c M3 M5 s where
  cx : s.cx = W.base .k3
  r8 : s.r8 = c.length
  r9 : s.r9 = (2 ^ L + 18446744073709551615 - (lows c).length) % W64
  r10 : s.r10 = step (2 ^ L)
  r11 : s.r11 = 2 ^ L - 1
  tab : ∀ k, k < c.length → le s.m2 (W.base .k2 + 2 * k) 2 = cells (c.getD k 0)
/-- The table after `q` steps: which cells have their symbol. -/
structure P2 (W : World) (L : Nat) (c : List Int) (q : Nat) (m : Nat → Asm.Byte) : Prop where
  low : ∀ t, t < (lows c).length → sym W m (2 ^ L - 1 - t) = (lows c).getD t 0
  put : ∀ j, j < q → place (2 ^ L) j < (others c).length → sym W m (place (2 ^ L) j) = (others c).getD (cnt (2 ^ L) (others c).length j) 0
/-- `r` cells of symbol `i` are done, and those of the symbols before it. `q` is the step at which the next cell is found, or where there is
none left, a place that is 0. -/
structure I2 (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (i r q : Nat) (s : St) : Prop extends K2 W L c M3 M5 s where
  i_le : i ≤ c.length
  r13 : s.r13 = i
  r12 : s.r12 = place (2 ^ L) q
  q_le : q ≤ 2 ^ L
  n : cnt (2 ^ L) (others c).length q = (othersTo c i).length + r
  more : (othersTo c i).length + r < (others c).length → q < 2 ^ L ∧ place (2 ^ L) q < (others c).length
  last : (othersTo c i).length + r = (others c).length → place (2 ^ L) q = 0
  p : P2 W L c q s.m4
/-- In the middle of a move to the next free cell. -/
structure A2 (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (i r q x : Nat) (s : St) : Prop extends K2 W L c M3 M5 s where
  i_lt : i < c.length
  r_lt : (othersTo c i).length + r < (others c).length
  r13 : s.r13 = i
  r14 : s.r14 = r
  r15 : s.r15 = x
  r12 : s.r12 = place (2 ^ L) q
  q_lt : q < 2 ^ L
  n : cnt (2 ^ L) (others c).length (q + 1) = (othersTo c i).length + r + 1
  p : P2 W L c (q + 1) s.m4
/-- After the loop. -/
structure O2 (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (s : St) : Prop extends Com W L c M3 M5 s where
  r8 : s.r8 = 0
  tab : ∀ k, k < c.length → le s.m2 (W.base .k2 + 2 * k) 2 = cells (c.getD k 0)
  sym : ∀ u, u < 2 ^ L → sym W s.m4 u = symbol (2 ^ L) c u

variable {W : World} {L : Nat} {c : List Int} {M3 M5 : Nat → Asm.Byte}
theorem place_lt (L q : Nat) : place (2 ^ L) q < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)

theorem adjust (a : Arch) (F : Fx W L c M3) {Q : St → Prop} {i r x : Nat}
    (go : ∀ t q, I2 W L c M3 M5 i (r + 1) q t → t.r14 = r + 1 → t.r15 = x → Run (code a) W Q (code a .spread_inner_loop_condition) t) :
    ∀ d q s, 2 ^ L - q = d → A2 W L c M3 M5 i r q x s → Run (code a) W Q (code a .adjust_position) s := by
  intro d
  obtain ⟨T1, T2, T3⟩ := F.v.size
  have tot := F.v.total; have n := F.n
  have al := cnt_all F.v.log (show (others c).length ≤ 2 ^ L by omega)
  induction d with
  | zero => intro q s hd h; have := h.q_lt; omega
  | succ d ih =>
    intro q s hd ⟨⟨C, cx, r8, r9, r10, r11, tab⟩, i_lt, r_lt, r13, r14, r15, r12, q_lt, hn, p⟩
    have b1 := place_lt L q; have b2 := place_lt L (q + 1)
    have ps := place_succ (2 ^ L) q
    have st : step (2 ^ L) < 2 ^ L := by simp only [step]; omega
    have e : (s.r12 + s.r10) &&& s.r11 = place (2 ^ L) (q + 1) := by rw [r11, Nat.and_two_pow_sub_one_eq_mod, r12, r10, ps]
    have ex : r + 1 < W64 := by omega
    have cs := cnt_succ (2 ^ L) (others c).length (q + 1)
    cases a <;>
    · uc; xs
      rw [e]
      xj b <;> simp only [slt_nn (show place (2 ^ L) (q + 1) < 9223372036854775808 by omega)
        (show s.r9 < 9223372036854775808 by omega), decide_eq_true_eq, decide_eq_false_iff_not] at b
      · -- The cell is taken.
        have f : ¬ place (2 ^ L) (q + 1) < (others c).length := by omega
        have q1 : q + 1 ≠ 2 ^ L := fun e => by rw [e, place_all] at f; omega
        rw [ite_eq_right f] at cs
        exact ih (q + 1) _ (by omega) ⟨⟨⟨C.1, C.2, C.3, C.4, C.5, C.6, C.7⟩, cx, r8, r9, r10, r11, tab⟩, i_lt, r_lt, r13, r14, r15, rfl, by omega, by rw [cs]; exact hn, p.low,
          fun j hj hf => p.put j (by rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl; exact h; exact absurd hf f) hf⟩
      · have f : place (2 ^ L) (q + 1) < (others c).length := by omega
        rw [ite_eq_left f] at cs
        xs
        refine .jmp (go _ (q + 1) ⟨⟨⟨C.1, C.2, C.3, C.4, C.5, C.6, C.7⟩, cx, r8, r9, r10, r11, tab⟩, by omega, r13, rfl, q_lt, hn, fun h => ⟨?_, f⟩, fun h => ?_, p⟩ ?_ r15)
        · refine Nat.lt_of_le_of_ne q_lt fun e => ?_
          rw [e, al] at hn; omega
        · by_cases e : q + 1 = 2 ^ L
          · rw [e, place_all]
          · have := cnt_mono (T := 2 ^ L) (free := (others c).length) (show q + 1 + 1 ≤ 2 ^ L by omega); omega
        · dsimp only; omega

/-- What the test of the inner loop compares. -/
theorem inner_slt (F : Fx W L c M3) {i r : Nat} (hi : i < c.length) (hr : r ≤ (c.getD i 0).toNat) :
    slt r (sx16 (le M3 (W.base .k3 + 2 * i) 2)) = decide (r < (c.getD i 0).toNat) := by
  have x := F.norm i hi; have g := F.v.ge i; have g' := F.v.le hi; have := F.v.size
  have gi : c.getD i 0 ≤ 512 := by unfold cells at g'; split at g' <;> omega
  rw [x, slt_def, sx16]; refine decide_eq_decide.mpr ?_; split <;> omega

theorem inner (a : Arch) (F : Fx W L c M3) {Q : St → Prop} {i : Nat} (hi : i < c.length)
    (go : ∀ t q, I2 W L c M3 M5 (i + 1) 0 q t → Run (code a) W Q (code a .spread_main_loop_condition) t) :
    ∀ d r q s, (c.getD i 0).toNat - r = d → r ≤ (c.getD i 0).toNat → I2 W L c M3 M5 i r q s → s.r14 = r →
      s.r15 = sx16 (le M3 (W.base .k3 + 2 * i) 2) → Run (code a) W Q (code a .spread_inner_loop_condition) s := by
  intro d
  obtain ⟨T1, T2, T3⟩ := F.v.size
  have tot := F.v.total; have n := F.n; have l4 := F.l4; have w4 := F.w4; have h4 := F.hi .k4
  induction d with
  | zero =>
    intro r q s hd hr ⟨⟨C, cx, r8, r9, r10, r11, tab⟩, i_le, r13, r12, q_le, hn, more, last, p⟩ r14 r15
    have sl := inner_slt F hi hr
    have l : (othersTo c (i + 1)).length + 0 = (othersTo c i).length + r := by rw [othersTo_succ, List.length_append, List.length_replicate]; omega
    cases a <;>
    · uc; xs
      xj b <;> rw [r14, r15, sl] at b <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at b
      · omega
      xs
      exact .jmp (go _ q ⟨⟨⟨C.1, C.2, C.3, C.4, C.5, C.6, C.7⟩, cx, r8, r9, r10, r11, tab⟩, hi, by dsimp only; omega, r12, q_le, l ▸ hn, l ▸ more, l ▸ last, p⟩)
  | succ d ih =>
    intro r q s hd hr ⟨⟨C, cx, r8, r9, r10, r11, tab⟩, i_le, r13, r12, q_le, hn, more, last, p⟩ r14 r15
    have sl := inner_slt F hi hr
    obtain ⟨o1, o2⟩ := others_at hi (show r < (c.getD i 0).toNat by omega)
    obtain ⟨q1, f⟩ := more o2
    have si := C.si
    have cs := cnt_succ (2 ^ L) (others c).length q
    rw [ite_eq_left f] at cs
    -- The table with symbol `i` in the cell.
    have key : ∀ m, m = put s.m4 (s.si + s.r12 * 8 + 1) 1 (byteOf s.r13) → P2 W L c (q + 1) m := by
      intro m e
      refine ⟨fun t ht => ?_, fun j hj hf => ?_⟩ <;> rw [sym, e, put_byte (by omega)]
      · rw [ite_eq_right (by omega)]; exact p.low t ht
      · by_cases e : j = q
        · subst e; rw [ite_eq_left (by omega), r13, hn]; exact o1.symm
        · rw [ite_eq_right fun x => e (place_inj F.v.log (by omega) q1 (by omega))]; exact p.put j (by omega) hf
    cases a <;>
    · uc; xs
      xj b <;> rw [r14, r15, sl] at b <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at b
      · uc; xs
        refine .jmp (adjust _ F (fun t q h h1 h2 => ih (r + 1) q t (by omega) (by omega) h h1 h2) _ q _ rfl
          ⟨⟨⟨C.1, C.2, C.3, C.4, C.5, C.6, C.7⟩, cx, r8, r9, r10, r11, tab⟩, hi, o2, r13, r14, r15, r12, q1, by omega, key _ rfl⟩)
      · omega

theorem spread_loop (a : Arch) (F : Fx W L c M3) {Q : St → Prop}
    (go : ∀ t, O2 W L c M3 M5 t → Run (code a) W Q (code a .build_table_main_table) t) :
    ∀ d i q s, c.length - i = d → I2 W L c M3 M5 i 0 q s → Run (code a) W Q (code a .spread_main_loop_condition) s := by
  intro d
  obtain ⟨T1, T2, T3⟩ := F.v.size
  have tot := F.v.total; have n := F.n; have l3 := F.l3; have h3 := F.hi .k3
  induction d with
  | zero =>
    intro i q s hd ⟨⟨C, cx, r8, r9, r10, r11, tab⟩, i_le, r13, r12, q_le, hn, more, last, p⟩
    obtain rfl : i = c.length := by omega
    have z := last rfl
    have hn : cnt (2 ^ L) (others c).length q = (others c).length := hn
    have fin : ∀ u, u < 2 ^ L → sym W s.m4 u = symbol (2 ^ L) c u := by
      intro u hu
      by_cases f : u < (others c).length
      · obtain ⟨j, hj, rfl⟩ := F.v.reach f
        rw [F.v.symbol_other hj f]
        refine p.put j (Nat.lt_of_not_le fun h => ?_) f
        have := cnt_mono (T := 2 ^ L) (free := (others c).length) h
        have := cnt_lt F.v.log (by omega) hj f; omega
      · have := p.low (2 ^ L - 1 - u) (by omega)
        rw [← F.v.symbol_low (by omega), show 2 ^ L - 1 - (2 ^ L - 1 - u) = u by omega] at this; exact this
    cases a <;>
    · uc; xs
      xl b
      · omega
      xs
      xj e
      · uc; xs
        exact .jmp (go _ ⟨⟨C.1, C.2, C.3, C.4, C.5, C.6, C.7⟩, rfl, tab, fin⟩)
      · omega
  | succ d ih =>
    intro i q s hd h
    have ⟨⟨C, cx, r8, r9, r10, r11, tab⟩, i_le, r13, r12, q_le, hn, more, last, p⟩ := h
    have m3 := C.m3
    cases a <;>
    · uc; xs
      xl b
      · uc; xs
        refine .jmp (inner _ F (by omega) (fun t q h => ih (i + 1) q t (by omega) h) _ 0 q _ rfl (Nat.zero_le _)
          ⟨⟨⟨C.1, C.2, C.3, C.4, C.5, C.6, C.7⟩, cx, r8, r9, r10, r11, tab⟩, i_le, r13, r12, q_le, hn, more, last, p⟩ rfl ?_)
        dsimp only; rw [m3]; congr 2; omega
      · omega
/-- The loop follows the first one. -/
theorem O1.start {s : St} (F : Fx W L c M3) (h : O1 W L c M3 M5 s) : I2 W L c M3 M5 0 0 0 s := by
  have := F.v.size
  refine ⟨⟨h.toCom, h.cx, h.r8, h.r9, h.r10, h.r11, h.tab⟩, Nat.zero_le _, h.r13, by rw [h.r12, place_zero], Nat.zero_le _, rfl, fun f => ⟨by omega, ?_⟩,
    fun _ => place_zero _, h.low, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  rw [place_zero]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) f
end Zstd.Fse
