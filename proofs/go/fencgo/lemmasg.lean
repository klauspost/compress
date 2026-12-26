import fencgo.lemmasf
import Bridge.Split
/-! What `vcgen +jp` knows behind the two `if`s and the `switch` of fse's `compress`, in one line each. -/
open Go2Lean Bridge Zstd.Written
namespace fencgo
local macro "a!" : term => `((by with_reducible assumption))
set_option hygiene false in
local notation "sym(" d ", " i ")" => (Scratch.ct d).symbolTT.data[(conv src.data[Int.toNat (Int64.toInt i)]! : Int64).toInt.toNat]!
variable {s : Scratch} {src : Slice UInt8} {r x3 y3 : Option bitWriter} {x2 x1 y2 y1 : cState} {x y : Int64}
/-- An odd number of symbols, or an even one: two or three are written. -/
theorem first_if (hr : ready s) (hk : known s src) (small : (src.data.size : Int) < 1073741824) (big : ¬ src.len ≤ 2)
    (n0 : ((r.getD default).nBits.toNat : Int) = 0) (c0 : ((r.getD default).bitContainer.toNat : Int) = 0) (o : eq (r.getD default).out s.Out) (rn : ¬ r = none)
    (h : (src.len &&& 1 = 1 ∧ ∃ a, s = a ∧ ∃ a1, s = a1 ∧ ∃ (_ : UInt8) (_ : symbolTransform) (r1 : Option cState), (¬ r1 = none ∧ landed a.ct.stateTable sym(a1, src.len - 1) (r1.getD default).state) ∧
        ∃ a, s = a ∧ ∃ a4, s = a4 ∧ ∃ (_ : UInt8) (_ : symbolTransform) (r2 : Option cState), (¬ r2 = none ∧ landed a.ct.stateTable sym(a4, src.len - 2) (r2.getD default).state) ∧
        ∃ a, s = a ∧ ∃ a7, s = a7 ∧ ∃ (_ : UInt8) (_ : symbolTransform) (q : Option cState) (b : Option bitWriter),
          (((¬ q = none ∧ ¬ b = none) ∧ clean (b.getD default)) ∧ gone a.ct.stateTable sym(a7, src.len - 3) (r1.getD default).state (q.getD default).state (r.getD default) (b.getD default)) ∧
          x3 = b ∧ x2 = q.getD default ∧ x1 = r2.getD default ∧ x = src.len - 3) ∨
      ¬ src.len &&& 1 = 1 ∧ ∃ a, s = a ∧ ∃ a1, s = a1 ∧ ∃ (_ : UInt8) (_ : symbolTransform) (r4 : Option cState), (¬ r4 = none ∧ landed a.ct.stateTable sym(a1, src.len - 1) (r4.getD default).state) ∧
        ∃ a, s = a ∧ ∃ a4, s = a4 ∧ ∃ (_ : UInt8) (_ : symbolTransform) (r5 : Option cState), (¬ r5 = none ∧ landed a.ct.stateTable sym(a4, src.len - 2) (r5.getD default).state) ∧
          x3 = r ∧ x2 = r5.getD default ∧ x1 = r4.getD default ∧ x = src.len - 2) :
    ¬ x3 = none ∧ clean (x3.getD default) ∧ ((x3.getD default).nBits.toNat : Int) ≤ 9 ∧ heldN s src x.toInt.toNat x2.state x1.state (x3.getD default) ∧ 0 ≤ x.toInt ∧ x.toInt < src.data.size ∧ x.toInt % 2 = 0 := by
  obtain ⟨l0, l1, l2, l3, -⟩ := ends small
  have nine : s.actualTableLog.toNat ≤ 9 := (log_le hr).1
  rw [Int64.le_iff_toInt_le, show Int64.toInt 2 = 2 from rfl] at big
  rw [and_one (by omega)] at h
  have g {a b : UInt16} (p : landed s.ct.stateTable sym(s, src.len - 2) a) (q : landed s.ct.stateTable sym(s, src.len - 1) b) := heldN_start hr hk (by omega) l2 l1 p q c0 n0 o
  rcases h with ⟨e, _, rfl, _, rfl, _, _, r1, ⟨-, h1⟩, _, rfl, _, rfl, _, _, r2, ⟨-, h2⟩, _, rfl, _, rfl, _, _, q, b, ⟨⟨⟨-, bn⟩, cl⟩, h3⟩, rfl, rfl, rfl, rfl⟩ |
    ⟨e, _, rfl, _, rfl, _, _, r4, ⟨-, h1⟩, _, rfl, _, rfl, _, _, r5, ⟨-, h2⟩, rfl, rfl, rfl, rfl⟩
  · obtain ⟨g, b⟩ := (g h2 h1).step hr hk pre_self h3 (by omega) (by omega) (by omega)
    exact ⟨bn, cl, by omega, g, by omega, by omega, by omega⟩
  · exact ⟨rn, clean_zero c0 n0, by omega, g h2 h1, by omega, by omega, by omega⟩
/-- Two more, so that a multiple of four is left. -/
theorem second_if (hr : ready s) (hk : known s src) (small : (src.data.size : Int) < 1073741824)
    (g : ¬ x3 = none ∧ clean (x3.getD default) ∧ ((x3.getD default).nBits.toNat : Int) ≤ 9 ∧ heldN s src x.toInt.toNat x2.state x1.state (x3.getD default) ∧ 0 ≤ x.toInt ∧ x.toInt < src.data.size ∧ x.toInt % 2 = 0)
    (h : (¬ x &&& 2 = 0 ∧ ∃ a, s = a ∧ ∃ a1, s = a1 ∧ ∃ (_ : UInt8) (_ : symbolTransform) (q : Option cState) (b : Option bitWriter),
          (((¬ q = none ∧ ¬ b = none) ∧ clean (b.getD default)) ∧ gone a.ct.stateTable sym(a1, x - 1) x1.state (q.getD default).state (x3.getD default) (b.getD default)) ∧
        ∃ a, s = a ∧ ∃ a5, s = a5 ∧ ∃ (_ : UInt8) (_ : symbolTransform) (q' : Option cState) (b' : Option bitWriter),
          (((¬ q' = none ∧ ¬ b' = none) ∧ clean (b'.getD default)) ∧ gone a.ct.stateTable sym(a5, x - 2) x2.state (q'.getD default).state (b.getD default) (b'.getD default)) ∧
          y3 = b' ∧ y2 = q'.getD default ∧ y1 = q.getD default ∧ y = x - 2) ∨
      x &&& 2 = 0 ∧ y3 = x3 ∧ y2 = x2 ∧ y1 = x1 ∧ y = x) :
    ¬ y3 = none ∧ clean (y3.getD default) ∧ ((y3.getD default).nBits.toNat : Int) ≤ 27 ∧ heldN s src y.toInt.toNat y2.state y1.state (y3.getD default) ∧ 0 ≤ y.toInt ∧ y.toInt < src.data.size ∧ y.toInt % 4 = 0 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
  have nine : s.actualTableLog.toNat ≤ 9 := (log_le hr).1
  obtain ⟨l1, l2⟩ := ends2 (i := x) (by omega) (by omega)
  rw [and_two g5] at h
  rcases h with ⟨e, _, rfl, _, rfl, _, _, q, b, ⟨⟨-, -⟩, h1⟩, _, rfl, _, rfl, _, _, q', b', ⟨⟨⟨-, bn⟩, cl⟩, h2⟩, rfl, rfl, rfl, rfl⟩ | ⟨e, rfl, rfl, rfl, rfl⟩
  · obtain ⟨k, b1⟩ := g4.step hr hk pre_self h1 (by omega) (by omega) (by omega)
    obtain ⟨k, b2⟩ := k.step hr hk pre_self h2 (by omega) (by omega) (by omega)
    exact ⟨bn, cl, by omega, k, by omega, by omega, by omega⟩
  · exact ⟨g1, g2, by omega, g4, g5, g6, by omega⟩
/-- What each of the four loops leaves. -/
abbrev Left (s : Scratch) (src : Slice UInt8) (p : Slice UInt8) (w : Option bitWriter) (c1 c2 : cState) : Prop :=
  ∃ p' w' c1' c2', ((((((¬ w' = none ∧ clean (w'.getD default)) ∧ ((w'.getD default).nBits.toNat : Int) ≤ 63) ∧ pre p' src) ∧ (p'.data.size : Int).tmod 4 = 0) ∧ held s src p' c1'.state c2'.state (w'.getD default)) ∧ ¬ 4 ≤ p'.len) ∧
    p = p' ∧ w = w' ∧ c1 = c1' ∧ c2 = c2'
theorem left_all {p : Slice UInt8} {z : Bool} {c1 c2 : cState} {w : Option bitWriter} (small : (src.data.size : Int) < 1073741824)
    (h : (z = true ∧ Left s src p w c1 c2) ∨ ¬ z = true ∧ ∃ a, s = a ∧ (((!a.zeroBits) = true ∧ Left s src p w c1 c2) ∨ ¬ (!a.zeroBits) = true ∧ ∃ a, s = a ∧ ((a.actualTableLog ≤ 8 ∧ Left s src p w c1 c2) ∨ ¬ a.actualTableLog ≤ 8 ∧ Left s src p w c1 c2))) :
    ¬ w = none ∧ clean (w.getD default) ∧ ((w.getD default).nBits.toNat : Int) ≤ 63 ∧ heldN s src 0 c1.state c2.state (w.getD default) := by
  have h : Left s src p w c1 c2 := by
    rcases h with ⟨-, h⟩ | ⟨-, _, rfl, ⟨-, h⟩ | ⟨-, _, rfl, ⟨-, h⟩ | ⟨-, h⟩⟩⟩ <;> exact h
  obtain ⟨p, w, c1, c2, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨l, l0, -⟩ := ends_pre h4 small
  rw [Int64.le_iff_toInt_le, show Int64.toInt 4 = 4 from rfl] at h7
  rw [tmod4] at h5
  refine ⟨h1, h2, h3, ?_⟩
  have g := held.toN h6
  rw [show p.data.size = 0 by omega] at g; exact g
end fencgo
