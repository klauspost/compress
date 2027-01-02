import Zstd.Fse.Spread
/-! The last loop of `buildDtable_asm`: it replaces the symbol in each cell by the cell's word. -/
namespace Zstd.Fse
open Zstd.Asm

/-- The word of a cell: what Go has for its symbol, `e`, with the number of bits and the base. -/
def word (e : Nat) (x : Cell) : Nat := e ||| x.bits ||| x.base * 65536
structure I3 (W : World) (L : Nat) (c : List Int) (M3 M5 : Nat → Asm.Byte) (u : Nat) (s : St) : Prop extends Com W L c M3 M5 s where
  r8 : s.r8 = u
  u_lt : u < 2 ^ L
  tab : ∀ k, k < c.length → le s.m2 (W.base .k2 + 2 * k) 2 = num L c u k
  sym : ∀ j, u ≤ j → j < 2 ^ L → sym W s.m4 j = symbol (2 ^ L) c j
  old : ∀ j, j < u → le s.m4 (W.base .k4 + 8 * j) 8 = word (le M5 (W.base .k5 + 8 * (cell L c j).sym) 8) (cell L c j)
/-- What the function leaves. -/
structure O3 (W : World) (L : Nat) (c : List Int) (M5 : Nat → Asm.Byte) (s : St) : Prop where
  rt : s.rt = 0
  all : ∀ j, j < 2 ^ L → le s.m4 (W.base .k4 + 8 * j) 8 = word (le M5 (W.base .k5 + 8 * (cell L c j).sym) 8) (cell L c j)

variable {W : World} {L : Nat} {c : List Int} {M3 M5 : Nat → Asm.Byte}
theorem clz_xor {x : Nat} (h0 : x ≠ 0) (h : x < 65536) : clz x ^^^ 63 = x.log2 := by
  have l : x.log2 < 16 := (Nat.log2_lt h0).mpr h
  rw [clz, ite_eq_right h0]
  generalize x.log2 = k at *
  revert k; decide
theorem cell_num (L : Nat) (c : List Int) (u : Nat) : cell L c u = ⟨symbol (2 ^ L) c u, L - (num L c u (symbol (2 ^ L) c u)).log2,
    num L c u (symbol (2 ^ L) c u) * 2 ^ (L - (num L c u (symbol (2 ^ L) c u)).log2) - 2 ^ L⟩ := rfl

theorem build_loop (a : Arch) (F : Fx W L c M3) {Q : St → Prop} (go : ∀ t, O3 W L c M5 t → Q t) :
    ∀ d u s, 2 ^ L - u = d → I3 W L c M3 M5 u s → Run (code a) W Q (code a .build_table_main_table) s := by
  intro d
  obtain ⟨T1, T2, T3⟩ := F.v.size
  have log := F.v.log
  have n := F.n; have l2 := F.l2; have l4 := F.l4; have l5 := F.l5; have w2 := F.w2; have w4 := F.w4
  have h2 := F.hi .k2; have h4 := F.hi .k4; have h5 := F.hi .k5
  induction d with
  | zero => intro u s hd h; have := h.u_lt; omega
  | succ d ih =>
    intro u s hd ⟨⟨ax, bx, dx, si, di, m3, m5⟩, r8, u_lt, tab, sy, old⟩
    obtain ⟨k1, k2⟩ := F.v.symbol_ok u_lt
    have cn := cell_num L c u
    have ns := num_succ (L := L) (c := c) u
    have e1 := sy u (Nat.le_refl _) u_lt
    have x1 := num_le (L := L) (c := c) u (symbol (2 ^ L) c u)
    have x2 : cells (c.getD (symbol (2 ^ L) c u) 0) ≤ num L c u (symbol (2 ^ L) c u) := Nat.le_add_right ..
    have x3 := F.v.le k1
    have e2 := tab _ k1
    generalize hσ : symbol (2 ^ L) c u = σ at *
    generalize hx : num L c u σ = x at *
    obtain ⟨y1, y2, y3⟩ := lead (L := L) (x := x) (by omega) (by omega)
    have e1 : le s.m4 (s.si + s.r8 * 8 + 1) 1 = σ := by rw [le_one, ← e1]; simp only [sym]; congr 2; omega
    have e2 : le s.m2 (s.bx + σ * 2) 2 = x := by rw [← e2]; congr 1; omega
    have el := clz_xor (x := x) (by omega) (by omega)
    have hb : (s.dx - x.log2) % 64 = L - x.log2 := by omega
    generalize hbits : L - x.log2 = b at *
    obtain ⟨y, hy⟩ : ∃ y, x * 2 ^ b = y := ⟨_, rfl⟩
    rw [hy] at y2 y3 cn
    have hy : x * 2 ^ b % W64 = y := by rw [hy]; omega
    have hz : (y - s.ax) % 65536 = y - 2 ^ L := by omega
    have lv := le_lt8 M5 (s.di + σ * 8)
    have a1 : s.di + σ * 8 = W.base .k5 + 8 * σ := by omega
    have a2 : s.dx - x.log2 = b := by omega
    -- What each architecture leaves.
    have new : ∀ m, m = put s.m4 (s.si + s.r8 * 8) 8 (byteOf (le M5 (s.di + σ * 8) 8 ||| (s.dx - x.log2) ||| (y - 2 ^ L) * 65536)) →
        ∀ j, j < u + 1 → le m (W.base .k4 + 8 * j) 8 = word (le M5 (W.base .k5 + 8 * (cell L c j).sym) 8) (cell L c j) := by
      intro m h3 j hj
      rw [h3]
      by_cases e : j = u
      · subst e
        rw [show s.si + s.r8 * 8 = W.base .k4 + 8 * j by omega, le_put, cn, word]
        · rw [a1, a2]
        · exact Nat.or_lt_two_pow (n := 64) (Nat.or_lt_two_pow lv (by omega)) (by omega)
      · rw [le_put_ne (by omega)]; exact old j (by omega)
    have key : ∀ {t : St}, Com W L c M3 M5 t → t.r8 = u + 1 → t.m2 = put s.m2 (s.bx + σ * 2) 2 (byteOf (x + 1)) →
        t.m4 = put s.m4 (s.si + s.r8 * 8) 8 (byteOf (le M5 (s.di + σ * 8) 8 ||| (s.dx - x.log2) ||| (y - 2 ^ L) * 65536)) →
        u + 1 < 2 ^ L → I3 W L c M3 M5 (u + 1) t := by
      intro t C h1 h2 h3 hu
      refine ⟨C, h1, hu, fun k hk => ?_, fun j h5 h6 => ?_, new _ h3⟩
      · rw [h2, ns]
        by_cases e : k = σ
        · subst e; rw [show s.bx + k * 2 = W.base .k2 + 2 * k by omega, le_put (by omega), ite_eq_left rfl, hx]
        · rw [le_put_ne (by omega), ite_eq_right (Ne.symm e)]; exact tab k hk
      · rw [← sy j (by omega) h6, sym, sym, h3]; congr 1; simp only [put]; exact ite_eq_right (by omega)
    cases a <;>
    · uc
      repeat (x1; try simp only [e1, e2, el, hb, hy, and_ffff, hz])
      xj q <;> rw [slt_nn (by omega) (by omega)] at q <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at q
      · uc; xs
        rw [m5]
        xl q'
        · refine ih (u + 1) _ (by omega) (key ?_ ?_ rfl rfl (by omega))
          · exact ⟨ax, bx, dx, si, di, m3, rfl⟩
          · dsimp only; omega
        · xs
          exact .ret (go _ ⟨rfl, fun j hj => new _ rfl j (by omega)⟩)
      · omega
end Zstd.Fse
