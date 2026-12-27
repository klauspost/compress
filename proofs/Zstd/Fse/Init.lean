import Zstd.Tac
import Zstd.Fse.Table
import Zstd.Fse.Code
/-! The first loop of `buildDtable_asm`: it puts how many cells each symbol gets in `stateTable`, and the symbols of probability -1 in the last
cells of the table. -/
namespace Zstd.Fse
open Zstd.Asm

/-- What a run is given: the regions of `Fse/Contract.lean`, a valid distribution `c`, and it in `norm`. -/
structure Fx (W : World) (L : Nat) (c : List Int) (M3 : Nat → Asm.Byte) : Prop where
  v : Valid L c
  n : c.length ≤ 256
  l0 : W.len .k0 = 32
  l1 : W.len .k1 = 3
  l2 : W.len .k2 = 2 * c.length
  l3 : W.len .k3 = 2 * c.length
  l4 : W.len .k4 = 8 * 2 ^ L
  l5 : W.len .k5 = 8 * c.length
  hi : ∀ k, W.base k + W.len k < 281474976710656
  w2 : W.wr .k2 = true
  w4 : W.wr .k4 = true
  norm : ∀ k, k < c.length → le M3 (W.base .k3 + 2 * k) 2 = (c.getD k 0 % 65536).toNat
/-- The registers that the loops share, and the regions that they leave as they are. -/
structure Com (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (s : St) : Prop where
  ax : s.ax = 2 ^ L
  bx : s.bx = W.base .k2
  dx : s.dx = L
  si : s.si = W.base .k4
  di : s.di = W.base .k5
  m3 : s.m3 = M3
  m5 : s.m5 = M5
/-- The byte of a cell that has its symbol until the last loop. -/
abbrev sym (W : World) (m : Nat → Asm.Byte) (u : Nat) : Nat := (m (W.base .k4 + 8 * u + 1)).toNat

structure I1 (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (i : Nat) (s : St) : Prop extends Com W L c M3 M5 s where
  cx : s.cx = W.base .k3
  r8 : s.r8 = c.length
  i_le : i ≤ c.length
  r10 : s.r10 = i
  r9 : s.r9 = (2 ^ L + 18446744073709551615 - (lowsTo c i).length) % W64
  tab : ∀ k, k < i → le s.m2 (W.base .k2 + 2 * k) 2 = cells (c.getD k 0)
  low : ∀ t, t < (lowsTo c i).length → sym W s.m4 (2 ^ L - 1 - t) = (lowsTo c i).getD t 0
/-- After the loop. -/
structure O1 (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (s : St) : Prop extends Com W L c M3 M5 s where
  cx : s.cx = W.base .k3
  r8 : s.r8 = c.length
  r9 : s.r9 = (2 ^ L + 18446744073709551615 - (lows c).length) % W64
  r10 : s.r10 = step (2 ^ L)
  r11 : s.r11 = 2 ^ L - 1
  r12 : s.r12 = 0
  r13 : s.r13 = 0
  tab : ∀ k, k < c.length → le s.m2 (W.base .k2 + 2 * k) 2 = cells (c.getD k 0)
  low : ∀ t, t < (lows c).length → sym W s.m4 (2 ^ L - 1 - t) = (lows c).getD t 0

variable {W : World} {L : Nat} {c : List Int} {M3 M5 : Nat → Asm.Byte}
theorem put_byte {m : Nat → Asm.Byte} {a b v : Nat} (h : v < 256) : (put m a 1 (byteOf v) b).toNat = if b = a then v else (m b).toNat := by
  simp only [put]
  by_cases e : b = a
  · subst e; rw [ite_eq_left (by omega), ite_eq_left rfl, Nat.sub_self]; simp [byteOf]; omega
  · rw [ite_eq_right (by omega), ite_eq_right e]

-- Both architectures are in one proof.
set_option maxHeartbeats 500000 in
theorem init_loop (a : Arch) (F : Fx W L c M3) {Q : St → Prop}
    (go : ∀ t, O1 W L c M3 M5 t → Run (code a) W Q (code a .spread_main_loop_condition) t) :
    ∀ d i s, c.length - i = d → I1 W L c M3 M5 i s → Run (code a) W Q (code a .init_main_loop_condition) s := by
  intro d
  obtain ⟨T1, T2, T3⟩ := F.v.size
  have n := F.n; have l2 := F.l2; have l3 := F.l3; have l4 := F.l4; have w2 := F.w2; have w4 := F.w4
  have h2 := F.hi .k2; have h3 := F.hi .k3; have h4 := F.hi .k4
  have tot := F.v.total
  induction d with
  | zero =>
    intro i s hd h
    obtain ⟨⟨ax, bx, dx, si, di, m3, m5⟩, cx, r8, i_le, r10, r9, tab, low⟩ := h
    obtain rfl : i = c.length := by omega
    cases a <;>
    · uc; xs
      xl b
      · omega
      xs
      refine .jmp (go _ ⟨⟨ax, bx, dx, si, di, m3, m5⟩, cx, r8, r9, ?_, ?_, rfl, rfl, tab, low⟩)
      · simp only [step, ax]
      · simp only [ax]
  | succ d ih =>
    intro i s hd h
    obtain ⟨⟨ax, bx, dx, si, di, m3, m5⟩, cx, r8, i_le, r10, r9, tab, low⟩ := h
    have hi : i < c.length := by omega
    have x := F.norm i hi
    have g := F.v.ge i; have g' := F.v.le hi
    have lx := le_lt2 M3 (W.base .k3 + 2 * i)
    have ls := lowsTo_succ c i
    have p : (lowsTo c (i + 1)).length ≤ (lows c).length := (lowsTo_pre (c := c) (show i + 1 ≤ c.length by omega)).length_le
    have xm := sx16_mod lx
    have ea : s.cx + s.r10 * 2 = W.base .k3 + 2 * i := by omega
    -- What each path does to memory.
    have key : ∀ {t : St} {v : Nat}, Com W L c M3 M5 t → t.cx = W.base .k3 → t.r8 = c.length → t.r10 = i + 1 →
        v % 65536 = cells (c.getD i 0) → t.m2 = put s.m2 (s.bx + s.r10 * 2) 2 (byteOf v) →
        (c.getD i 0 = -1 → t.r9 = (s.r9 + 18446744073709551615) % W64 ∧ t.m4 = put s.m4 (s.si + s.r9 * 8 + 1) 1 (byteOf s.r10)) →
        (¬ c.getD i 0 = -1 → t.r9 = s.r9 ∧ t.m4 = s.m4) → I1 W L c M3 M5 (i + 1) t := by
      intro t v h1 h2 h3 h4' h5 h6 h7 h8
      have tb : ∀ k, k < i + 1 → le t.m2 (W.base .k2 + 2 * k) 2 = cells (c.getD k 0) := by
        intro k hk
        rw [h6]
        by_cases e : k = i
        · subst e; rw [show s.bx + s.r10 * 2 = W.base .k2 + 2 * k by omega, le_put_mod]; exact h5
        · rw [le_put_ne (by omega)]; exact tab k (by omega)
      by_cases e : c.getD i 0 = -1
      · obtain ⟨e1, e2⟩ := h7 e
        rw [ite_eq_left e] at ls
        have ll : (lowsTo c (i + 1)).length = (lowsTo c i).length + 1 := by rw [ls]; simp
        have er : s.r9 = 2 ^ L - 1 - (lowsTo c i).length := by omega
        refine ⟨h1, h2, h3, hi, h4', by omega, tb, fun k hk => ?_⟩
        rw [sym, e2, put_byte (by omega)]
        by_cases q : k = (lowsTo c i).length
        · subst q; rw [ite_eq_left (by omega), ls]; simp [List.getD_eq_getElem?_getD, r10]
        · rw [ite_eq_right (by omega), getD_pre (lowsTo_pre (Nat.le_succ i)) (by omega)]; exact low k (by omega)
      · obtain ⟨e1, e2⟩ := h8 e
        rw [ite_eq_right e, List.append_nil] at ls
        exact ⟨h1, h2, h3, hi, h4', by rw [ls]; omega, tb, by rw [ls, e2]; exact low⟩
    have pl : c.getD i 0 = -1 → (lowsTo c i).length < 2 ^ L := fun e => by
      rw [ls, ite_eq_left e] at p; simp at p; omega
    have gi : c.getD i 0 ≤ 512 := by unfold cells at g'; split at g' <;> omega
    cases a <;>
    · uc; xs
      xl b
      · uc; xs
        rw [m3, ea]
        generalize sx16 _ = r at *
        simp only [and_ffff, Nat.reduceMod, xm]
        xj e
        · have e : ¬ c.getD i 0 = -1 := by omega
          have lc : cells (c.getD i 0) = (c.getD i 0).toNat := ite_eq_right e
          uc; xs
          refine .jmp (ih _ _ (by omega) (key (v := r) ⟨ax, bx, dx, si, di, rfl, m5⟩ cx r8 ?_ ?_ rfl (fun q => absurd q e) fun _ => ⟨rfl, rfl⟩))
          · dsimp only; omega
          · omega
        · have e : c.getD i 0 = -1 := by omega
          have := pl e
          have lc : cells (c.getD i 0) = 1 := ite_eq_left e
          xs
          refine .jmp ?_
          uc; xs
          refine .jmp (ih _ _ (by omega) (key (v := 1) ⟨ax, bx, dx, si, di, rfl, m5⟩ cx r8 ?_ ?_ rfl (fun _ => ⟨?_, rfl⟩) fun q => absurd e q))
          · dsimp only; omega
          · omega
          · dsimp only; omega
      · omega
end Zstd.Fse
