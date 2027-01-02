import huffgo.lemmast
/-! `ReadTable`: what `vcgen` asks of the function itself. -/
open Go2Lean Std.WP Bridge
set_option linter.unusedVariables false
namespace huffgo
open Zstd.Huff
/-- The weights of the symbols. -/
abbrev wsOf (s : Scratch) : List Nat := (nb s.huffWeight).take s.symbolLen.toNat
theorem firsts.nb {w a : Slice UInt8} {n : UInt16} (h : firsts w n a) : nb a = (nb w).take n.toNat := by
  have h : a.data.toList = w.data.toList.take n.toNat := h
  show a.data.toList.map _ = _
  rw [h, List.map_take]
theorem i12 : Int64.toInt 12 = 12 := rfl
theorem i13 : Int64.toInt 13 = 13 := rfl
theorem i14 : Int64.toInt 14 = 14 := rfl
theorem i15 : Int64.toInt 15 = 15 := rfl
theorem i2048 : Int64.toInt 2048 = 2048 := rfl
theorem conv32_i' {x : UInt32} : (conv x : Int64).toInt = x.toNat := conv32_i x
theorem shl1 {n : UInt32} (h : n.toNat < 32) : (if n.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat n.toNat else 0).toNat = 2 ^ n.toNat := by
  rw [ite_eq_left h, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := n.toNat) (by omega), Nat.mod_eq_of_lt h, Nat.shiftLeft_eq, show (1 : UInt32).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
theorem or4 {a b c d : UInt32} (h : (a ||| b ||| c ||| d) = 0) : a.toNat = 0 ∧ b.toNat = 0 ∧ c.toNat = 0 ∧ d.toNat = 0 := by
  have h := congrArg UInt32.toNat h
  simp only [UInt32.toNat_or, show (0 : UInt32).toNat = 0 from rfl] at h
  simp only [Nat.or_eq_zero_iff] at h
  omega
/-- No weight is above 11. -/
theorem no_high {R : Slice UInt32} {b : UInt8} {x : Bool} (h : 15 < b ∧ x = true ∨ ¬ 15 < b ∧ ∃ (_ _ _ _ : UInt32), x = decide (¬ (R.data[(Int64.toInt 12).toNat]! ||| R.data[(Int64.toInt 13).toNat]! ||| R.data[(Int64.toInt 14).toNat]! ||| R.data[(Int64.toInt 15).toNat]!) = 0)) (n : ¬ x = true) :
    b.toNat ≤ 15 ∧ ∀ r, 11 < r → r ≤ 15 → (R.data[r]!).toNat = 0 := by
  obtain ⟨-, h⟩ | ⟨h1, -, -, -, -, h⟩ := h
  · exact absurd h n
  · rw [h] at n
    have g := or4 (Classical.not_not.1 fun q => n (decide_eq_true q))
    refine ⟨by rw [UInt8.lt_iff_toNat_lt] at h1; exact Nat.not_lt.1 h1, fun r r1 r2 => ?_⟩
    have : r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact g.1
    · exact g.2.1
    · exact g.2.2.1
    · exact g.2.2.2
theorem two_of {R : Slice UInt32} {x : Bool} (h : R.data[(Int64.toInt 1).toNat]! < 2 ∧ x = true ∨ ¬ R.data[(Int64.toInt 1).toNat]! < 2 ∧ ∃ (_ : UInt32), x = decide (¬ (R.data[(Int64.toInt 1).toNat]! &&& 1) = 0)) (n : ¬ x = true) : 2 ≤ (R.data[1]!).toNat := by
  obtain ⟨-, h⟩ | ⟨h1, -⟩ := h
  · exact absurd h n
  · rw [UInt32.lt_iff_toNat_lt] at h1; exact Nat.not_lt.1 h1
abbrev restOf (T l : UInt32) : UInt32 := (if (l + 1).toNat < 32 then 1 <<< UInt32.ofNat (l + 1).toNat else 0) - T
/-- How many entries are left for the last symbol. -/
theorem rest_of {T l : UInt32} (T0 : ¬ T = 0) (hl : log2 T l) (h : ¬ 11 < l + 1) :
    (restOf T l).toNat = 2 ^ (l.toNat + 1) - T.toNat ∧ 0 < T.toNat ∧ T.toNat < 2 ^ (l.toNat + 1) ∧ (l + 1).toNat = l.toNat + 1 ∧ l.toNat ≤ 10 := by
  have t0 : T.toNat ≠ 0 := fun q => T0 (UInt32.toNat_inj.1 q)
  have hl : l.toNat = Nat.log2 T.toNat := hl
  have l31 : l.toNat < 32 := by rw [hl]; exact (Nat.log2_lt t0).2 T.toNat_lt
  have e : (l + 1).toNat = l.toNat + 1 := by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
  rw [UInt32.lt_iff_toNat_lt, e] at h
  have h : l.toNat ≤ 10 := by change ¬ 11 < _ at h; omega
  obtain ⟨a, b⟩ := (Nat.log2_eq_iff t0).1 rfl
  rw [← hl] at b
  refine ⟨?_, by omega, b, e, h⟩
  have p := shl1 (n := l + 1) (by omega)
  rw [e] at p
  unfold restOf
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e, p]; omega), e, p]
theorem rest_ne {T l : UInt32} (T0 : ¬ T = 0) (hl : log2 T l) (h : ¬ 11 < l + 1) : ¬ (((restOf T l).toNat : Nat) : Int) = 0 := by
  have := rest_of T0 hl h; omega
theorem last_of' {T l lw : UInt32} (T0 : ¬ T = 0) (hl : log2 T l) (h : ¬ 11 < l + 1) (g : log2 (restOf T l) lw) : lw.toNat ≤ 10 ∧ (lw + 1).toNat = lw.toNat + 1 ∧ (conv (lw + 1) : Int64).toInt = lw.toNat + 1 := by
  obtain ⟨a, b, c, d, e⟩ := rest_of T0 hl h
  have g : lw.toNat = Nat.log2 _ := g
  have p : 2 ^ (l.toNat + 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  have q : lw.toNat < 11 := by rw [g]; exact (Nat.log2_lt (by omega)).2 (by omega)
  have e' : (lw + 1).toNat = lw.toNat + 1 := by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
  exact ⟨by omega, e', by rw [conv32_i, e']; rfl⟩
/-- The first rank starts at 0. -/
theorem ranked_start {v : Scratch} {xs hw : Slice UInt8} {R R' : Slice UInt32} {T l lw lw' : UInt32} {b : UInt8} (Z : v.symbolLen.toNat ≤ 255 ∧ v.huffWeight.data.size = 256) (c : counted xs R T b) (f : firsts v.huffWeight v.symbolLen xs)
    (hi : b.toNat ≤ 15 ∧ ∀ r, 11 < r → r ≤ 15 → (R.data[r]!).toNat = 0) (T0 : ¬ T = 0) (hl : log2 T l) (h11 : ¬ 11 < l + 1)
    (hp : (if lw.toNat < 32 then 1 <<< UInt32.ofNat lw.toNat else 0) = restOf T l) (g : log2 (restOf T l) lw) (l1 : hw.data.size = v.huffWeight.data.size) (e1 : ∀ k : Nat, hw.data[k]! = if k = (conv v.symbolLen : Int64).toInt.toNat then conv (lw' + 1) else v.huffWeight.data[k]!) (g' : log2 (restOf T l) lw')
    (l2 : R'.data.size = R.data.size) (e2 : ∀ k : Nat, R'.data[k]! = if k = (conv (lw' + 1) : Int64).toInt.toNat then R.data[(conv (lw' + 1) : Int64).toInt.toNat]! + 1 else R.data[k]!) (two : 2 ≤ (R'.data[1]!).toNat) :
    ranked { symbolLen := v.symbolLen + 1, actualTableLog := conv (l + 1), dt := v.dt, huffWeight := hw, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore } R' 1 0 ∧ wsOf { symbolLen := v.symbolLen + 1, actualTableLog := conv (l + 1), dt := v.dt, huffWeight := hw, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore } = nb xs ++ [lw'.toNat + 1] ∧ Codes (nb xs ++ [lw'.toNat + 1]) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := rest_of T0 hl h11
  obtain ⟨w1, w2, w3⟩ := last_of' T0 hl h11 g'
  have ll : lw = lw' := UInt32.toNat_inj.1 (Eq.trans (b := Nat.log2 (restOf T l).toNat) g (Eq.symm g'))
  subst ll
  have g : lw.toNat = Nat.log2 (restOf T l).toNat := g
  have hp := congrArg UInt32.toNat hp
  rw [shl1 (by omega), g] at hp
  have xl : (nb xs).length = v.symbolLen.toNat := by rw [f.nb, List.length_take, nb_len, Z.2]; omega
  have sl : (v.symbolLen + 1).toNat = v.symbolLen.toNat + 1 := by rw [UInt16.toNat_add, show (1 : UInt16).toNat = 1 from rfl]; omega
  have lg : (conv (l + 1) : UInt8).toNat = l.toNat + 1 := by rw [conv32_8, r4]; omega
  have ws : wsOf { symbolLen := v.symbolLen + 1, actualTableLog := conv (l + 1), dt := v.dt, huffWeight := hw, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore } = nb xs ++ [lw.toNat + 1] := by
    unfold wsOf; dsimp only
    rw [sl, List.take_succ_eq_append_getElem (by rw [nb_len, l1, Z.2]; omega)]
    have k1 : v.symbolLen.toNat < hw.data.size := by rw [l1, Z.2]; omega
    congr 1
    · rw [f.nb]
      refine List.ext_getElem (by simp [l1]) fun k k1 k2 => ?_
      have k1 : k < v.symbolLen.toNat := by simp at k1; omega
      have k3 : k < hw.data.size := by omega
      have k4 : k < v.huffWeight.data.size := by omega
      have := e1 k
      rw [conv16_i, ite_eq_right (by omega)] at this
      simp only [k3, k4, getElem!_pos] at this
      simp [this]
    · have := e1 v.symbolLen.toNat
      rw [conv16_i, ite_eq_left (by omega)] at this
      simp only [k1, getElem!_pos] at this
      simp only [List.getElem_map, Array.getElem_toList, this, conv32_8, w2]
      congr 1; omega
  suffices q : ranked { symbolLen := v.symbolLen + 1, actualTableLog := conv (l + 1), dt := v.dt, huffWeight := hw, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore } R' 1 0 ∧ Codes (nb xs ++ [lw.toNat + 1]) from ⟨q.1, ws, q.2⟩
  obtain ⟨c1, c2, c3, c4, -⟩ := c
  have le : ∀ w ∈ nb xs, w ≤ 15 := fun w hw => Nat.le_trans (c4 w hw) hi.1
  have md : (nb xs).map (· % 16) = nb xs := by
    conv => rhs; rw [← List.map_id (nb xs)]
    exact List.map_congr_left fun w hw => Nat.mod_eq_of_lt (Nat.lt_succ_of_le (le w hw))
  change ∀ x, x < 16 → _ = cnt ((nb xs).map (· % 16)) x at c2
  rw [md] at c2
  have ex : (lw + 1).toNat = lw.toNat + 1 := w2
  have ix : (conv (lw + 1) : Int64).toInt.toNat = lw.toNat + 1 := by omega
  rw [ix] at e2
  have small : ∀ x, x < 16 → (R.data[x]!).toNat ≤ 255 := fun x hx => by rw [c2 x hx]; exact Nat.le_trans cnt_le (by omega)
  have r' : ∀ x, x < 16 → (R'.data[x]!).toNat = cnt (nb xs ++ [lw.toNat + 1]) x := by
    intro x hx
    rw [cnt_append, cnt_one, e2, ← c2 x hx]
    by_cases q : x = lw.toNat + 1
    · subst q; rw [ite_eq_left rfl, ite_eq_left rfl, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
      have := small _ hx; omega
    · rw [ite_eq_right q, ite_eq_right q]; rfl
  have T' : T.toNat = acc (cnt (nb xs)) 15 := by
    rw [c3]; exact acc_congr fun r _ h => c2 r (by omega)
  have W := (whole_of (ws := nb xs) (L := l.toNat + 1) (lw := lw.toNat + 1) T' (fun r a b => by rw [← c2 r (by omega)]; exact hi.2 r a b) le (by omega) (by rw [show l.toNat = Nat.log2 T.toNat from hl]) (by omega)
    (by rw [g, r1]) (by rw [← r1]; exact hp) (by rw [← r' 1 (by omega)]; exact two)).1
  refine ⟨?_, _, W, List.count_pos_iff.1 (show 0 < cnt _ 1 by rw [← r' 1 (by omega)]; omega), by simp⟩
  change Ranked (conv (l + 1) : UInt8).toNat (wsOf _) (ns R') 1 0
  rw [lg, ws]
  refine Ranked.start W (by simp [l2, c1]) fun m hm => ?_
  rw [get_ns (by omega), r' _ (by omega)]
theorem get_out {t : Slice UInt32} {k : Nat} (h : t.data.size ≤ k) : (ns t).getD k 0 = 0 := by simp [List.getD_eq_getElem?_getD, h]
theorem Ranked.up {L n next : Nat} {ws r r' : List Nat} (g : Ranked L ws r n next) (h1 : 1 ≤ n) (hn : n ≤ L) (hs : r'.length = r.length) (hr : ∀ j, r'.getD j 0 = if j = n then next else r.getD j 0) : Ranked L ws r' (n + 1) (next + r.getD n 0 * 2 ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e := g.ranks m (by omega)
  rw [ite_eq_right (by omega)] at e
  have nx := g.next
  rw [Nat.add_sub_cancel] at nx ⊢
  refine ⟨g.all, hs.trans g.size, by rw [e, nx]; rfl, fun k hk => ?_⟩
  rw [hr]
  by_cases q : k = m
  · subst q; rw [ite_eq_left rfl, ite_eq_left (by omega), nx]
  · rw [ite_eq_right (by omega), g.ranks k hk]
    by_cases q' : k + 1 < m + 1
    · rw [ite_eq_left q', ite_eq_left (by omega)]
    · rw [ite_eq_right q', ite_eq_right (by omega)]
theorem next8 {n : UInt8} {l : UInt32} (h11 : ¬ 11 < l + 1) (h : n < conv (l + 1) + 1) : (n + 1).toNat = n.toNat + 1 ∧ (conv (l + 1) : UInt8).toNat = (l + 1).toNat ∧ (l + 1).toNat ≤ 11 ∧ n.toNat ≤ (l + 1).toNat := by
  have a : ¬ 11 < (l + 1).toNat := by rw [UInt32.lt_iff_toNat_lt] at h11; exact h11
  have c : (conv (l + 1) : UInt8).toNat = (l + 1).toNat := by rw [conv32_8]; omega
  have d : (conv (l + 1) + 1 : UInt8).toNat = (l + 1).toNat + 1 := by rw [UInt8.toNat_add, c, show (1 : UInt8).toNat = 1 from rfl]; omega
  rw [UInt8.lt_iff_toNat_lt, d] at h
  exact ⟨by rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl]; omega, c, by omega, by omega⟩
theorem done8 {n : UInt8} {l : UInt32} (h11 : ¬ 11 < l + 1) (h : ¬ n < conv (l + 1) + 1) : (conv (l + 1) : UInt8).toNat < n.toNat := by
  have a : ¬ 11 < (l + 1).toNat := by rw [UInt32.lt_iff_toNat_lt] at h11; exact h11
  have c : (conv (l + 1) : UInt8).toNat = (l + 1).toNat := by rw [conv32_8]; omega
  have d : (conv (l + 1) + 1 : UInt8).toNat = (l + 1).toNat + 1 := by rw [UInt8.toNat_add, c, show (1 : UInt8).toNat = 1 from rfl]; omega
  rw [UInt8.lt_iff_toNat_lt, d] at h; omega
theorem ranked.size {s : Scratch} {R : Slice UInt32} {n : UInt8} {x : UInt32} (g : ranked s R n x) : R.data.size = 16 := by
  have : (ns R).length = 16 := Zstd.Huff.Ranked.size g
  simpa using this
theorem ranked_step {s : Scratch} {R R' : Slice UInt32} {n : UInt8} {x l : UInt32} (g : ranked s R n x) (hs : s.actualTableLog = conv (l + 1)) (h1 : 1 ≤ (n.toNat : Int)) (h11 : ¬ 11 < l + 1) (h : n < conv (l + 1) + 1)
    (l1 : R'.data.size = R.data.size) (e : ∀ k : Nat, R'.data[k]! = if k = (conv n : Int64).toInt.toNat then x else R.data[k]!) :
    ranked s R' (n + 1) (x + if (n - 1).toNat < 32 then R.data[(conv n : Int64).toInt.toNat]! <<< UInt32.ofNat (n - 1).toNat else 0) := by
  obtain ⟨a, b, c, d⟩ := next8 h11 h
  have z := g.size
  have g : Ranked s.actualTableLog.toNat (wsOf s) (ns R) n.toNat x.toNat := g
  have nn : (conv n : Int64).toInt.toNat = n.toNat := by rw [conv8_i]; rfl
  have m1 : (n - 1).toNat = n.toNat - 1 := sub8 (k := 1) (by decide) (by omega)
  have u := Ranked.up (r' := ns R') g (by omega) (by rw [hs, b]; exact d) (by simp [l1]) (fun j => by
    by_cases q : j < 16
    · rw [get_ns (by omega), get_ns (by omega), e, nn]; split <;> rfl
    · rw [ite_eq_right (by omega), get_out (by omega), get_out (by omega)])
  have top := acc_mono (R := cnt (wsOf s)) (show n.toNat ≤ s.actualTableLog.toNat by rw [hs, b]; exact d)
  have L11 := g.all.log
  have p : 2 ^ s.actualTableLog.toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) L11.2
  rw [g.all.sum] at top
  have nx := u.next
  rw [Nat.add_sub_cancel, get_ns (by omega)] at nx
  change Ranked s.actualTableLog.toNat (wsOf s) (ns R') (n + 1).toNat (UInt32.toNat _)
  have : (x + if (n - 1).toNat < 32 then R.data[(conv n : Int64).toInt.toNat]! <<< UInt32.ofNat (n - 1).toNat else 0).toNat = x.toNat + (R.data[n.toNat]!).toNat * 2 ^ (n.toNat - 1) := by
    rw [m1, nn, ite_eq_left (by omega), UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := n.toNat - 1) (by omega), Nat.mod_eq_of_lt (a := n.toNat - 1) (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := _ * _) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [this, a, ← get_ns (t := R) (by omega)]; exact u
theorem last_lt {T l lw : UInt32} {R : Slice UInt32} {xs : Slice UInt8} {b : UInt8} (c : counted xs R T b) (T0 : ¬ T = 0) (hl : log2 T l) (h : ¬ 11 < l + 1) (g : log2 (restOf T l) lw) : (conv (lw + 1) : Int64).toInt < R.data.size := by
  have := last_of' T0 hl h g; have := c.1; omega
theorem last_log {T l : UInt32} (T0 : ¬ T = 0) (hl : log2 T l) (h : ¬ 11 < l + 1) : (((1 : UInt8).toNat : Nat) : Int) ≤ ((conv (l + 1) : UInt8).toNat : Nat) + 1 := by
  change (1 : Int) ≤ _; omega
/-! ### Before the histogram -/
/-- What the first part of `ReadTable` has read from `w`: `u` is `w` without its first byte, the weights are in `v`, and `x` is what is left. Its first byte is `c`. -/
structure From (c : UInt8) (w u x : Slice UInt8) (v : Scratch) : Prop where
  head : nb w = c.toNat :: nb u
  read : ∃ used, Zstd.Input.Weights c.toNat (nb u) (wsOf v) used ∧ nb x = (nb u).drop used
  sole : ∀ ws used, Zstd.Input.Weights c.toNat (nb u) ws used → ws = wsOf v
  size : v.symbolLen.toNat ≤ 255 ∧ v.huffWeight.data.size = 256
theorem behind.nb {b r : Slice UInt8} {n : Int64} (h : behind b n r) : nb r = (nb b).drop n.toInt.toNat := by
  have h : r.data.toList = b.data.toList.drop n.toInt.toNat := h
  show r.data.toList.map _ = _
  rw [h, List.map_drop]
theorem head_of {w u : Slice UInt8} (h0 : 0 < w.data.size) (hb : behind w 1 u) : nb w = (w.data[(Int64.toInt 0).toNat]!).toNat :: nb u := by
  rw [hb.nb, show (Int64.toInt 1).toNat = 1 from rfl, show (Int64.toInt 0).toNat = 0 from rfl, ← nb_get h0]
  match e : nb w with
  | [] => have := congrArg List.length e; rw [nb_len, List.length_nil] at this; omega
  | a :: l => rfl
/-- The number of bytes of `c - 127` weights. -/
theorem half8 {c : UInt8} (h : 128 ≤ c.toNat) : (c - 127).toNat = c.toNat - 127 ∧ ((c - 127 + 1) / 2).toNat = (c.toNat - 127 + 1) / 2 := by
  have cl := c.toNat_lt
  have d : (c - 127).toNat = c.toNat - 127 := sub8 (k := 127) (by decide) (by omega)
  exact ⟨d, by rw [UInt8.toNat_div, UInt8.toNat_add, d, show UInt8.toNat 1 = 1 from rfl, show UInt8.toNat 2 = 2 from rfl]; omega⟩
theorem front_nb {b r : Slice UInt8} {n : Int64} (h : front b n r) : nb r = (nb b).take n.toInt.toNat := by
  have h : r.data.toList = b.data.toList.take n.toInt.toNat := h
  show r.data.toList.map _ = _
  rw [h, List.map_take]
theorem from_ok {w u x : Slice UInt8} {v : Scratch} {C' G H' : Prop} {C M : UInt8 → Prop} {E1 E2 E3 : Slice UInt8 → Prop} (h0 : ¬ w.len ≤ 1) (hb : behind w 1 u)
    (h : (128 ≤ w.data[(Int64.toInt 0).toNat]! ∧ ¬ u.len < conv ((w.data[(Int64.toInt 0).toNat]! - 127 + 1) / 2) ∧ ∃ (s1 : Option Scratch) (n : UInt8),
          (((((¬ s1 = none ∧ ((s1.getD default).huffWeight.data.size : Int) = 256) ∧ C n) ∧ M n) ∧ halves (s1.getD default).huffWeight u n) ∧ ¬ n < w.data[(Int64.toInt 0).toNat]! - 127) ∧
          ∃ v1, s1 = some v1 ∧ ∃ a, (E1 a ∧ behind u (conv ((w.data[(Int64.toInt 0).toNat]! - 127 + 1) / 2)) a) ∧ x = a ∧
            v = { symbolLen := conv (w.data[(Int64.toInt 0).toNat]! - 127), actualTableLog := v1.actualTableLog, dt := v1.dt, huffWeight := v1.huffWeight, prevTable := v1.prevTable, prevTableLog := v1.prevTableLog, canRestore := v1.canRestore } ∧ G) ∨
      ¬ 128 ≤ w.data[(Int64.toInt 0).toNat]! ∧ ¬ u.len < conv w.data[(Int64.toInt 0).toNat]! ∧ ∃ (_ : UInt8), C' ∧ ∃ a0, ((a0.data.size : Int) = (conv w.data[(Int64.toInt 0).toNat]! : Int64).toInt ∧ front u (conv w.data[(Int64.toInt 0).toNat]!) a0) ∧ ∃ (a : Int64) (e : Option Go2Lean.Err) (b : Option Scratch),
          (((¬ b = none ∧ (if ¬ b = none then ((b.getD default).huffWeight.data.size : Int) else 256) = 256) ∧ 0 ≤ a.toInt) ∧ (e = none ∧ a.toInt ≤ 255 → weighs a0 (b.getD default).huffWeight a) ∧ (¬ e = none ∨ 255 < a.toInt → weightless a0) ∧ E3 a0) ∧ ¬ e.isSome = true ∧ ¬ 255 < a ∧
          ∃ v1, b = some v1 ∧ ∃ a2, (E2 a2 ∧ behind u (conv w.data[(Int64.toInt 0).toNat]!) a2) ∧ x = a2 ∧ v = { symbolLen := conv a, actualTableLog := v1.actualTableLog, dt := v1.dt, huffWeight := v1.huffWeight, prevTable := v1.prevTable, prevTableLog := v1.prevTableLog, canRestore := v1.canRestore } ∧ H') : From w.data[(Int64.toInt 0).toNat]! w u x v := by
  have w0 : 0 < w.data.size := by rw [Int64.le_iff_toInt_le, len_int, show Int64.toInt 1 = 1 from rfl] at h0; omega
  have hd := head_of w0 hb
  generalize w.data[(Int64.toInt 0).toNat]! = c at *
  have cl := c.toNat_lt
  obtain ⟨c1, c2, s1, n, ⟨⟨⟨⟨⟨-, q⟩, -⟩, -⟩, ha⟩, hn⟩, v1, rfl, a, ⟨-, ba⟩, rfl, rfl, -⟩ | ⟨c1, c2, -, -, a0, ⟨z, f⟩, a, e, b, ⟨⟨⟨some', q⟩, q0⟩, good, -⟩, e0, q1, v1, rfl, a2, ⟨-, ba⟩, rfl, rfl, -⟩ := h
  · rw [Option.getD_some] at q ha
    rw [UInt8.le_iff_toNat_le, show UInt8.toNat 128 = 128 from rfl] at c1
    obtain ⟨d, d2⟩ := half8 c1
    rw [Int64.lt_iff_toInt_lt, len_int, conv8_i, d2] at c2
    rw [UInt8.lt_iff_toNat_lt, d] at hn
    have ha : ∀ k : Nat, k < n.toNat → (v1.huffWeight.data[k]!).toNat = (Zstd.Huff.halves (nb u)).getD k 0 := ha
    have S : (conv (c - 127) : UInt16).toNat = c.toNat - 127 := by rw [conv8_16, d]
    suffices E : (nb v1.huffWeight).take (conv (c - 127) : UInt16).toNat = (Zstd.Huff.halves (nb u)).take (c.toNat - 127) by
      refine ⟨hd, ⟨(c.toNat - 127 + 1) / 2, ?_, by rw [ba.nb, conv8_i, d2]; rfl⟩, fun ws used w => (weights_direct w c1).2.1.trans E.symm, ⟨by dsimp only; rw [S]; omega, by dsimp only; omega⟩⟩
      change Zstd.Input.Weights _ _ ((nb v1.huffWeight).take (conv (c - 127) : UInt16).toNat) _
      rw [E]; exact .direct c1 (by rw [nb_len]; omega)
    rw [S]
    have hl := halves_length (nb u)
    rw [nb_len] at hl
    refine List.ext_getElem (by rw [List.length_take, List.length_take, nb_len, hl]; omega) fun k k1 k2 => ?_
    rw [List.length_take] at k1 k2
    have := ha k (by omega)
    rw [← nb_get (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  · rw [ite_eq_left some', Option.getD_some] at q
    rw [UInt8.le_iff_toNat_le, show UInt8.toNat 128 = 128 from rfl] at c1
    rw [Int64.lt_iff_toInt_lt, show Int64.toInt 255 = 255 from rfl] at q1
    have e0 : e = none := by cases e with | none => rfl | some => exact absurd rfl e0
    have good := good ⟨e0, by omega⟩
    rw [Option.getD_some] at good
    have good : Zstd.Input.Sole a0.data.size (nb a0) ((nb v1.huffWeight).take a.toInt.toNat) := good
    rw [Int64.lt_iff_toInt_lt, len_int, conv8_i] at c2
    rw [conv8_i] at z
    rw [front_nb f, conv8_i, show a0.data.size = c.toNat by omega, show ((c.toNat : Nat) : Int).toNat = c.toNat from rfl] at good
    have cn : (conv a : UInt16).toNat = a.toInt.toNat := convi_16 q0 (by omega)
    have E : wsOf { symbolLen := conv a, actualTableLog := v1.actualTableLog, dt := v1.dt, huffWeight := v1.huffWeight, prevTable := v1.prevTable, prevTableLog := v1.prevTableLog, canRestore := v1.canRestore } = (nb v1.huffWeight).take a.toInt.toNat := by rw [← cn]
    refine ⟨hd, ⟨c.toNat, by rw [E]; exact (Zstd.Input.weights_take (by omega) (by rw [nb_len]; omega)).2 good.1, by rw [ba.nb, conv8_i]; rfl⟩,
      fun ws used w => by rw [E]; exact good.2 ws used ((Zstd.Input.weights_take (by omega) (by rw [nb_len]; omega)).1 w), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
/-! ### What an error says -/
theorem unfit_small {w : Slice UInt8} (h : w.len ≤ 1) : unfit w := by
  rw [Int64.le_iff_toInt_le, len_int, show Int64.toInt 1 = 1 from rfl] at h
  intro c tl ws x used e hw
  have l := congrArg List.length e
  rw [nb_len, List.length_cons] at l
  by_cases hc : 128 ≤ c
  · have := (weights_direct hw hc).1; omega
  · have := Zstd.Input.weights_fits (by omega) hw; omega
/-- The first byte is `c`, and what is behind it has no weights. -/
theorem unfit_none {w u : Slice UInt8} (h0 : ¬ w.len ≤ 1) (hb : behind w 1 u) (h : ∀ ws used, ¬ Zstd.Input.Weights (w.data[(Int64.toInt 0).toNat]!).toNat (nb u) ws used) : unfit w := by
  rw [Int64.le_iff_toInt_le, len_int, show Int64.toInt 1 = 1 from rfl] at h0
  intro c tl ws x used e hw
  have e : nb w = c :: tl := e
  rw [head_of (by omega) hb] at e
  obtain ⟨e1, e2⟩ := List.cons.inj e
  subst e1 e2; exact absurd hw (h ws used)
theorem unfit_short {w u : Slice UInt8} (h0 : ¬ w.len ≤ 1) (hb : behind w 1 u) (hc : 128 ≤ w.data[(Int64.toInt 0).toNat]!) (h : u.len < conv ((w.data[(Int64.toInt 0).toNat]! - 127 + 1) / 2)) : unfit w :=
  unfit_none h0 hb fun ws used hw => by
    rw [UInt8.le_iff_toNat_le, show UInt8.toNat 128 = 128 from rfl] at hc
    have := (weights_direct hw hc).1
    rw [Int64.lt_iff_toInt_lt, len_int, conv8_i, (half8 (by omega)).2] at h
    rw [nb_len] at this
    omega
theorem low_byte {c : UInt8} (h : ¬ 128 ≤ c) : c.toNat < 128 := by rw [UInt8.le_iff_toNat_le, show UInt8.toNat 128 = 128 from rfl] at h; omega
theorem unfit_cut {w u : Slice UInt8} (h0 : ¬ w.len ≤ 1) (hb : behind w 1 u) (hc : ¬ 128 ≤ w.data[(Int64.toInt 0).toNat]!) (h : u.len < conv w.data[(Int64.toInt 0).toNat]!) : unfit w :=
  unfit_none h0 hb fun ws used hw => by
    have := (Zstd.Input.weights_fits (low_byte hc) hw).2.1
    rw [Int64.lt_iff_toInt_lt, len_int, conv8_i] at h
    rw [nb_len] at this
    omega
theorem stream_mod {u : Slice UInt8} (h : 0 < u.data.size) : Zstd.Huff.stream (nb u) % 16 = (u.data[(Int64.toInt 0).toNat]!).toNat % 16 := by
  rw [show (Int64.toInt 0).toNat = 0 from rfl, ← nb_get h]
  match e : nb u with
  | [] => have := congrArg List.length e; rw [nb_len, List.length_nil] at this; omega
  | a :: l => simp only [Zstd.Huff.stream, List.getD_cons_zero]; omega
theorem nibble {c : UInt8} : ((c &&& 15) + 5).toNat = c.toNat % 16 + 5 := by
  rw [UInt8.toNat_add, UInt8.toNat_and, show UInt8.toNat 15 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show UInt8.toNat 5 = 5 from rfl]; omega
theorem stream_take {l : List Nat} {n : Nat} (h : 0 < n) : Zstd.Huff.stream (l.take n) % 16 = Zstd.Huff.stream l % 16 := by
  match l, n with
  | [], _ => simp
  | a :: l, n + 1 => simp only [List.take_succ_cons, Zstd.Huff.stream]; omega
theorem unfit_big {w u : Slice UInt8} (h0 : ¬ w.len ≤ 1) (hb : behind w 1 u) (hc : ¬ 128 ≤ w.data[(Int64.toInt 0).toNat]!) (h : 6 < (u.data[(Int64.toInt 0).toNat]! &&& 15) + 5) : unfit w :=
  unfit_none h0 hb fun ws used hw => by
    have f := Zstd.Input.weights_fits (low_byte hc) hw
    have := Zstd.Input.weights_log (fun b hb => nb_lt b hb) (low_byte hc) hw
    rw [stream_take f.1, stream_mod (by have := f.2.1; rw [nb_len] at this; omega)] at this
    rw [UInt8.lt_iff_toNat_lt, nibble, show UInt8.toNat 6 = 6 from rfl] at h; omega
theorem first_in {w u : Slice UInt8} (h0 : ¬ w.len ≤ 1) (z : (u.data.size : Int) = (w.data.size : Int) - Int64.toInt 1) : 0 < u.data.size := by
  rw [Int64.le_iff_toInt_le, len_int, show Int64.toInt 1 = 1 from rfl] at h0
  rw [show Int64.toInt 1 = 1 from rfl] at z; omega
theorem cut_127 {c : UInt8} {r : Slice UInt8} (hc : ¬ 128 ≤ c) (z : (r.data.size : Int) = (conv c : Int64).toInt) : (r.data.size : Int) ≤ 127 := by
  have := low_byte hc; rw [conv8_i] at z; omega
theorem low6_ok {c : UInt8} {u r : Slice UInt8} (f : front u (conv c) r) (h : ¬ 6 < (u.data[(Int64.toInt 0).toNat]! &&& 15) + 5) (hu : 0 < u.data.size) : low6 r := by
  change Zstd.Huff.stream (nb r) % 16 ≤ 1
  rw [front_nb f]
  rw [UInt8.lt_iff_toNat_lt, nibble, show UInt8.toNat 6 = 6 from rfl] at h
  by_cases q : 0 < (conv c : Int64).toInt.toNat
  · rw [stream_take q, stream_mod hu]; omega
  · rw [show (conv c : Int64).toInt.toNat = 0 by omega]; simp [Zstd.Huff.stream]
theorem unfit_fse {w u r : Slice UInt8} (h0 : ¬ w.len ≤ 1) (hb : behind w 1 u) (hc : ¬ 128 ≤ w.data[(Int64.toInt 0).toNat]!) (hs : ¬ u.len < conv w.data[(Int64.toInt 0).toNat]!)
    (z : (r.data.size : Int) = (conv w.data[(Int64.toInt 0).toNat]! : Int64).toInt) (f : front u (conv w.data[(Int64.toInt 0).toNat]!) r) {e : Option Go2Lean.Err} {n : Int64} (g : ¬ e = none ∨ 255 < n.toInt → weightless r)
    (h : e.isSome = true ∨ 255 < n) : unfit w :=
  unfit_none h0 hb fun ws used hw => by
    have c := low_byte hc
    rw [Int64.lt_iff_toInt_lt, len_int, conv8_i] at hs
    rw [conv8_i] at z
    have h : ∀ ws used, ¬ Zstd.Input.Weights r.data.size (nb r) ws used := g (h.imp (fun q => by rintro rfl; cases q) (fun q => by rw [Int64.lt_iff_toInt_lt] at q; exact q))
    rw [front_nb f, conv8_i, show r.data.size = (w.data[(Int64.toInt 0).toNat]!).toNat by omega] at h
    exact h ws used ((Zstd.Input.weights_take c (by rw [nb_len]; omega)).1 hw)
/-- The weights are those that Go has, and no last one makes a table of them. -/
theorem unfit_of {c0 : UInt8} {w u x xs : Slice UInt8} {v : Scratch} (F : From c0 w u x v) (f : firsts v.huffWeight v.symbolLen xs) (no : ∀ x, ¬ Codes (nb xs ++ [x])) : unfit w := by
  intro c tl ws l used e hw
  have e : nb w = c :: tl := e
  rw [F.head] at e
  obtain ⟨e1, e2⟩ := List.cons.inj e
  rw [← e1, ← e2] at hw
  rw [F.sole ws used hw, show wsOf v = nb xs from f.nb.symm]; exact no l
theorem counted.sum {xs : Slice UInt8} {R : Slice UInt32} {T : UInt32} {b : UInt8} (c : counted xs R T b) (le : ∀ w ∈ nb xs, w < 16) : (∀ x, x < 16 → (R.data[x]!).toNat = cnt (nb xs) x) ∧ T.toNat = acc (cnt (nb xs)) 15 ∧ b.toNat < 16 := by
  obtain ⟨-, c2, c3, -, c5⟩ := c
  have md : (nb xs).map (· % 16) = nb xs := by
    conv => rhs; rw [← List.map_id (nb xs)]
    exact List.map_congr_left fun w hw => Nat.mod_eq_of_lt (le w hw)
  change ∀ x, x < 16 → _ = cnt ((nb xs).map (· % 16)) x at c2
  rw [md] at c2
  exact ⟨c2, by rw [c3]; exact acc_congr fun r _ h => c2 r (by omega), c5 le⟩
theorem unfit_high {c0 : UInt8} {w u x xs : Slice UInt8} {v : Scratch} {R : Slice UInt32} {T : UInt32} {b : UInt8} (F : From c0 w u x v) (f : firsts v.huffWeight v.symbolLen xs) (c : counted xs R T b)
    (h : 15 < b ∨ ¬ 15 < b ∧ ∃ (_ _ _ _ : UInt32), true = decide (¬ (R.data[(Int64.toInt 12).toNat]! ||| R.data[(Int64.toInt 13).toNat]! ||| R.data[(Int64.toInt 14).toNat]! ||| R.data[(Int64.toInt 15).toNat]!) = 0)) : unfit w :=
  unfit_of F f fun l q => by
    obtain ⟨L, -, -, -, -, le, -⟩ := q.sum
    obtain ⟨c1, -, c3⟩ := c.sum fun w hw => Nat.lt_of_le_of_lt (le w hw) (by decide)
    rcases h with h | ⟨-, -, -, -, -, h⟩
    · rw [UInt8.lt_iff_toNat_lt, show UInt8.toNat 15 = 15 from rfl] at h; omega
    · refine of_decide_eq_true h.symm ?_
      have z : ∀ r, 11 < r → r < 16 → R.data[r]! = 0 := fun r r1 r2 => UInt32.toNat_inj.1 (by
        rw [c1 r r2]; exact List.count_eq_zero.2 fun m => by have := le r m; omega)
      rw [show (Int64.toInt 12).toNat = 12 from rfl, show (Int64.toInt 13).toNat = 13 from rfl, show (Int64.toInt 14).toNat = 14 from rfl, show (Int64.toInt 15).toNat = 15 from rfl,
        z 12 (by decide) (by decide), z 13 (by decide) (by decide), z 14 (by decide) (by decide), z 15 (by decide) (by decide)]; rfl
/-- What the weights say of the numbers that Go has, if they make a table. -/
theorem go_codes {xs : Slice UInt8} {R : Slice UInt32} {T : UInt32} {b : UInt8} {l : Nat} (q : Codes (nb xs ++ [l])) (c : counted xs R T b) : (∀ x, x < 16 → (R.data[x]!).toNat = cnt (nb xs) x) ∧
    T.toNat ≠ 0 ∧ T.toNat.log2 + 1 ≤ 11 ∧ l = (2 ^ (T.toNat.log2 + 1) - T.toNat).log2 + 1 ∧ 2 ^ (2 ^ (T.toNat.log2 + 1) - T.toNat).log2 = 2 ^ (T.toNat.log2 + 1) - T.toNat := by
  obtain ⟨L, -, -, -, -, le, -⟩ := q.sum
  obtain ⟨c1, c2, -⟩ := c.sum fun w hw => Nat.lt_of_le_of_lt (le w hw) (by decide)
  exact ⟨c1, q.log c2⟩
theorem unfit_zero {c0 : UInt8} {w u x xs : Slice UInt8} {v : Scratch} {R : Slice UInt32} {b : UInt8} (F : From c0 w u x v) (f : firsts v.huffWeight v.symbolLen xs) (c : counted xs R 0 b) : unfit w :=
  unfit_of F f fun _ q => (go_codes q c).2.1 rfl
theorem unfit_log {c0 : UInt8} {w u x xs : Slice UInt8} {v : Scratch} {R : Slice UInt32} {T l : UInt32} {b : UInt8} (F : From c0 w u x v) (f : firsts v.huffWeight v.symbolLen xs) (c : counted xs R T b) (hl : log2 T l) (h : 11 < l + 1) : unfit w :=
  unfit_of F f fun _ q => by
    have a := (go_codes q c).2.2.1
    have hl : l.toNat = Nat.log2 T.toNat := hl
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, show UInt32.toNat 1 = 1 from rfl, show UInt32.toNat 11 = 11 from rfl] at h
    omega
theorem unfit_rest {c0 : UInt8} {w u x xs : Slice UInt8} {v : Scratch} {R : Slice UInt32} {T l lw : UInt32} {b : UInt8} (F : From c0 w u x v) (f : firsts v.huffWeight v.symbolLen xs) (c : counted xs R T b) (T0 : ¬ T = 0) (hl : log2 T l) (h11 : ¬ 11 < l + 1)
    (h : ¬ (if lw.toNat < 32 then 1 <<< UInt32.ofNat lw.toNat else 0) = restOf T l) (g : log2 (restOf T l) lw) : unfit w :=
  unfit_of F f fun _ q => by
    have a := (go_codes q c).2.2.2.2
    have r := (rest_of T0 hl h11).1
    have hl : l.toNat = Nat.log2 T.toNat := hl
    have g' : lw.toNat = Nat.log2 (restOf T l).toNat := g
    refine h (UInt32.toNat_inj.1 ?_)
    rw [shl1 (by have := (last_of' T0 hl h11 g).1; omega), g', r, hl]; exact a
theorem unfit_min {c0 : UInt8} {w u x xs : Slice UInt8} {v : Scratch} {R R' : Slice UInt32} {T l lw : UInt32} {b : UInt8} (F : From c0 w u x v) (f : firsts v.huffWeight v.symbolLen xs) (c : counted xs R T b) (T0 : ¬ T = 0) (hl : log2 T l) (h11 : ¬ 11 < l + 1)
    (g : log2 (restOf T l) lw) (e : ∀ k : Nat, R'.data[k]! = if k = (conv (lw + 1) : Int64).toInt.toNat then R.data[(conv (lw + 1) : Int64).toInt.toNat]! + 1 else R.data[k]!)
    (h : R'.data[(Int64.toInt 1).toNat]! < 2 ∨ ¬ R'.data[(Int64.toInt 1).toNat]! < 2 ∧ ∃ (_ : UInt32), true = decide (¬ (R'.data[(Int64.toInt 1).toNat]! &&& 1) = 0)) : unfit w :=
  unfit_of F f fun y q => by
    obtain ⟨a1, -, -, a4, -⟩ := go_codes q c
    obtain ⟨L, -, -, -, -, -, -, two, even⟩ := q.sum
    have r := (rest_of T0 hl h11).1
    have w3 := (last_of' T0 hl h11 g).2.2
    have hl : l.toNat = Nat.log2 T.toNat := hl
    have g : lw.toNat = Nat.log2 (restOf T l).toNat := g
    rw [← hl, ← r, ← g] at a4
    have sm : cnt (nb xs) 1 ≤ 255 := by
      refine Nat.le_trans cnt_le ?_
      rw [f.nb, List.length_take]; have := F.size.1; omega
    have : (R'.data[1]!).toNat = cnt (nb xs ++ [y]) 1 := by
      rw [cnt_append, cnt_one, e, ← a1 1 (by decide)]
      rw [← a1 1 (by decide)] at sm
      rw [show (conv (lw + 1) : Int64).toInt.toNat = lw.toNat + 1 by omega, a4]
      split
      · rename_i z; rw [← z, UInt32.toNat_add, show UInt32.toNat 1 = 1 from rfl]; omega
      · rfl
    rw [show (Int64.toInt 1).toNat = 1 from rfl] at h
    rcases h with h | ⟨-, -, h⟩
    · rw [UInt32.lt_iff_toNat_lt, show UInt32.toNat 2 = 2 from rfl] at h; omega
    · refine of_decide_eq_true h.symm (UInt32.toNat_inj.1 ?_)
      rw [UInt32.toNat_and, show UInt32.toNat 1 = 1 from rfl, Nat.and_one_is_mod, this, even]; rfl
/-! ### The weights that it has read -/
/-- The loop that takes two weights from each byte. -/
theorem half_of {c n : UInt8} {a : Slice UInt8} (h : 128 ≤ c) (l : ¬ a.len < conv ((c - 127 + 1) / 2)) (hn : n < c - 127) :
    (n / 2).toNat < a.data.size ∧ (n + 1).toNat = n.toNat + 1 ∧ (n + 2).toNat = n.toNat + 2 ∧ (c - 127).toNat ≤ 128 ∧ n.toNat < (c - 127).toNat := by
  have cl := c.toNat_lt
  rw [UInt8.le_iff_toNat_le, show UInt8.toNat 128 = 128 from rfl] at h
  have d : (c - 127).toNat = c.toNat - 127 := sub8 (k := 127) (by decide) (by omega)
  have e : (c - 127 + 1).toNat = c.toNat - 126 := by rw [UInt8.toNat_add, d, show UInt8.toNat 1 = 1 from rfl]; omega
  rw [UInt8.lt_iff_toNat_lt, d] at hn
  rw [Int64.lt_iff_toInt_lt, len_int, conv8_i, UInt8.toNat_div, e, show UInt8.toNat 2 = 2 from rfl] at l
  refine ⟨by rw [UInt8.toNat_div, show UInt8.toNat 2 = 2 from rfl]; omega, by rw [UInt8.toNat_add, show UInt8.toNat 1 = 1 from rfl]; omega, by rw [UInt8.toNat_add, show UInt8.toNat 2 = 2 from rfl]; omega, by omega, by omega⟩
theorem halves_start {w : Slice UInt8} {u : Slice UInt8} : halves w u 0 := fun k hk => absurd hk (Nat.not_lt_zero k)
theorem even_step {u : Slice UInt8} {c n : UInt8} (h : 128 ≤ c) (l : ¬ u.len < conv ((c - 127 + 1) / 2)) (hn : n < c - 127) (h2 : Int.tmod (n.toNat : Int) 2 = 0) : Int.tmod ((n + 2).toNat : Int) 2 = 0 := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega)] at h2
  rw [(half_of h l hn).2.2.1, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
/-- Two more weights, from the next byte. -/
theorem halves_step {w a b u : Slice UInt8} {c n : UInt8} (g : halves w u n) (hw : (w.data.size : Int) = 256) (h : 128 ≤ c) (l : ¬ u.len < conv ((c - 127 + 1) / 2)) (hn : n < c - 127) (h2 : Int.tmod (n.toNat : Int) 2 = 0)
    (e1 : ∀ k : Nat, a.data[k]! = if k = (conv n : Int64).toInt.toNat then u.data[(conv (n / 2) : Int64).toInt.toNat]! >>> 4 else w.data[k]!)
    (e2 : ∀ k : Nat, b.data[k]! = if k = (conv (n + 1) : Int64).toInt.toNat then u.data[(conv (n / 2) : Int64).toInt.toNat]! &&& 15 else a.data[k]!) (s1 : a.data.size = w.data.size) : halves b u (n + 2) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := half_of h l hn
  have g : ∀ k : Nat, k < n.toNat → (w.data[k]!).toNat = (Zstd.Huff.halves (nb u)).getD k 0 := g
  rw [Int.tmod_eq_emod_of_nonneg (by omega)] at h2
  have d : (n / 2).toNat = n.toNat / 2 := by rw [UInt8.toNat_div, show UInt8.toNat 2 = 2 from rfl]
  simp only [conv8_i, Int.toNat_natCast, a2, d] at e1 e2
  change ∀ k : Nat, k < (n + 2).toNat → (b.data[k]!).toNat = (Zstd.Huff.halves (nb u)).getD k 0
  intro k hk
  rw [a3] at hk
  rw [e2]
  by_cases q : k = n.toNat + 1
  · rw [ite_eq_left q, halves_get, ite_eq_right (by omega), show k / 2 = n.toNat / 2 by omega, nb_get (by omega), UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  · rw [ite_eq_right q, e1]
    by_cases q' : k = n.toNat
    · rw [ite_eq_left q', halves_get, ite_eq_left (by omega), show k / 2 = n.toNat / 2 by omega, nb_get (by omega), UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    · rw [ite_eq_right q']; exact g k (by omega)
theorem taken_dt {w x : Slice UInt8} {s : Scratch} {d : dTable} (h : taken w s x) : taken w { symbolLen := s.symbolLen, actualTableLog := s.actualTableLog, dt := d, huffWeight := s.huffWeight, prevTable := s.prevTable, prevTableLog := s.prevTableLog, canRestore := s.canRestore } x := h
theorem taken_start {c0 : UInt8} {A v : Scratch} {n : UInt16} {l : UInt8} {w u x xs hw : Slice UInt8} {y : Nat} {P : Prop} (F : From c0 w u x v) (f : firsts v.huffWeight v.symbolLen xs)
    (g : P ∧ wsOf { symbolLen := n, actualTableLog := l, dt := v.dt, huffWeight := hw, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore } = nb xs ++ [y] ∧ Codes (nb xs ++ [y])) (t : A.symbolLen = n ∧ A.actualTableLog = l ∧ A.huffWeight = hw ∧ A.dt.single.data.size = 2048) : taken w A x := by
  obtain ⟨t1, -, t3, -⟩ := t
  obtain ⟨-, g1, g2⟩ := g
  have e : wsOf A = nb xs ++ [y] := by rw [← g1]; unfold wsOf; rw [t1, t3]
  obtain ⟨used, r1, r2⟩ := F.read
  refine ⟨_, _, used, F.head, (show Codes (wsOf A) by rw [e]; exact g2), ?_, r2⟩
  change Zstd.Input.Weights _ (nb u) (wsOf A).dropLast _
  rw [e, List.dropLast_concat, f.nb]; exact r1
theorem fits_in {x : UInt8} {a : Slice UInt8} (h : ¬ a.len < conv x) : (conv x : Int64).toInt ≤ (a.data.size : Int) := by
  rw [Int64.lt_iff_toInt_lt, len_int] at h; omega
theorem ne_zero {T : UInt32} (h : ¬ T = 0) : ¬ ((T.toNat : Nat) : Int) = 0 := fun q => h (UInt32.toNat_inj.1 (Int.ofNat_inj.1 q))
/-! ### Filling the table -/
abbrev es (t : Slice dEntrySingle) : List Nat := t.data.toList.map (·.entry.toNat)
theorem get_es {t : Slice dEntrySingle} {k : Nat} : (es t).getD k 0 = (t.data[k]!).entry.toNat := by
  by_cases h : k < t.data.size
  · simp [List.getD_eq_getElem?_getD, h]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := es t) (i := k) (by simp; omega), getElem!_neg t.data k h]; rfl
theorem table_of {A v : Scratch} {n : UInt16} {l : UInt8} {w : Slice UInt8} (h : (¬ v.dt.single.len = 2048 ∧ ∃ a : Slice dEntrySingle, ((a.data.size : Int) = Int64.toInt 2048 ∧ ∀ k : Nat, a.data[k]! = default) ∧
      ∃ v1 : Scratch, { symbolLen := n, actualTableLog := l, dt := v.dt, huffWeight := w, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore } = v1 ∧ A = { symbolLen := v1.symbolLen, actualTableLog := v1.actualTableLog, dt := { single := a }, huffWeight := v1.huffWeight, prevTable := v1.prevTable, prevTableLog := v1.prevTableLog, canRestore := v1.canRestore }) ∨
      v.dt.single.len = 2048 ∧ A = { symbolLen := n, actualTableLog := l, dt := v.dt, huffWeight := w, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore }) :
    A.symbolLen = n ∧ A.actualTableLog = l ∧ A.huffWeight = w ∧ A.dt.single.data.size = 2048 := by
  obtain ⟨-, a, ⟨h1, -⟩, _, rfl, rfl⟩ | ⟨h1, rfl⟩ := h
  · exact ⟨rfl, rfl, rfl, by rw [i2048] at h1; dsimp only; omega⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    have := congrArg Int64.toInt h1
    rw [len_int, i2048] at this; dsimp only; omega
theorem laid_start {A v : Scratch} {n : UInt16} {l : UInt8} {w : Slice UInt8} {R : Slice UInt32} {m : UInt8} {x : UInt32} (g : ranked { symbolLen := n, actualTableLog := l, dt := v.dt, huffWeight := w, prevTable := v.prevTable, prevTableLog := v.prevTableLog, canRestore := v.canRestore } R m x) (h : l.toNat < m.toNat)
    (t : A.symbolLen = n ∧ A.actualTableLog = l ∧ A.huffWeight = w ∧ A.dt.single.data.size = 2048) : laid A R 0 := by
  obtain ⟨rfl, rfl, rfl, t⟩ := t
  exact Ranked.laid (e := es A.dt.single) g h (by simp [t])
theorem laid_end {s : Scratch} {R : Slice UInt32} {i : Int64} {xs : Slice UInt8} (g : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h : ¬ i < xs.len) : made s := by
  have g : Laid s.actualTableLog.toNat (wsOf s) (ns R) (es s.dt.single) i.toInt.toNat := g
  rw [Int64.lt_iff_toInt_lt, len_int] at h
  have a : (wsOf s).length ≤ i.toInt.toNat := by rw [wsOf, ← f.nb, nb_len]; omega
  have t := g.table a
  exact ⟨⟨t.1, by have := g.size.2; simpa using this⟩, t.2, g.all, g.entries a⟩
theorem weight_at {s : Scratch} {i : Int64} {xs : Slice UInt8} (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) : i.toInt.toNat < (wsOf s).length ∧ (wsOf s).getD i.toInt.toNat 0 = (xs.data[i.toInt.toNat]!).toNat := by
  rw [Int64.lt_iff_toInt_lt, len_int] at h
  have k : i.toInt.toNat < xs.data.size := by omega
  rw [wsOf, ← f.nb]
  exact ⟨by rw [nb_len]; exact k, nb_get k⟩
theorem laid_skip {s : Scratch} {R : Slice UInt32} {i : Int64} {xs : Slice UInt8} (g : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : xs.data[i.toInt.toNat]! = 0) : laid s R (i + 1) := by
  obtain ⟨a, b⟩ := weight_at f h0 h
  have e := next_lt h
  change Laid _ (wsOf s) (ns R) (es s.dt.single) (i + 1).toInt.toNat
  rw [e, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]
  exact Laid.skip g a (by rw [b, z]; rfl)
/-- How many entries a weight fills. -/
abbrev lenOf (w : UInt8) : UInt32 := (if w.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat w.toNat else 0) >>> 1
theorem len_of {w : UInt8} (h1 : 1 ≤ w.toNat) (h : w.toNat ≤ 11) : (lenOf w).toNat = 2 ^ (w.toNat - 1) := by
  have a := shl1 (n := conv w) (by rw [conv8_32]; omega)
  rw [conv8_32] at a
  rw [lenOf, UInt32.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow, show (UInt32.toNat 1 % 32) = 1 from rfl]
  obtain ⟨m, hm⟩ : ∃ m, w.toNat = m + 1 := ⟨w.toNat - 1, by omega⟩
  rw [hm, Nat.pow_succ, Nat.add_sub_cancel]; omega
/-- What is known of the next symbol: its weight is `w`. -/
theorem room_of {s : Scratch} {R : Slice UInt32} {i : Int64} {xs : Slice UInt8} (g : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : ¬ xs.data[i.toInt.toNat]! = 0) :
    1 ≤ (xs.data[i.toInt.toNat]!).toNat ∧ (xs.data[i.toInt.toNat]!).toNat ≤ 11 ∧ (xs.data[i.toInt.toNat]!).toNat ≤ s.actualTableLog.toNat ∧ s.actualTableLog.toNat ≤ 11 ∧ R.data.size = 16 ∧ s.dt.single.data.size = 2048 ∧
    (lenOf xs.data[i.toInt.toNat]!).toNat = 2 ^ ((xs.data[i.toInt.toNat]!).toNat - 1) ∧ (R.data[(xs.data[i.toInt.toNat]!).toNat]! + lenOf xs.data[i.toInt.toNat]!).toNat = (R.data[(xs.data[i.toInt.toNat]!).toNat]!).toNat + 2 ^ ((xs.data[i.toInt.toNat]!).toNat - 1) ∧
    (R.data[(xs.data[i.toInt.toNat]!).toNat]!).toNat + 2 ^ ((xs.data[i.toInt.toNat]!).toNat - 1) ≤ 2048 := by
  obtain ⟨a, b⟩ := weight_at f h0 h
  have g : Laid s.actualTableLog.toNat (wsOf s) (ns R) (es s.dt.single) i.toInt.toNat := g
  have z : (xs.data[i.toInt.toNat]!).toNat ≠ 0 := fun q => z (UInt8.toNat_inj.1 q)
  obtain ⟨r1, r2, r3⟩ := g.room a (by rw [b]; exact z)
  have L := g.all.log
  have sz : R.data.size = 16 := by simpa using g.size.1
  have sd : s.dt.single.data.size = 2048 := by simpa using g.size.2
  rw [b] at r1 r2 r3
  rw [get_ns (by omega)] at r3
  have p : 2 ^ s.actualTableLog.toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) L.2
  have l := len_of r1 (by omega)
  exact ⟨r1, by omega, r2, L.2, sz, sd, l, by rw [UInt32.toNat_add, l]; omega, by omega⟩
theorem room_le {s : Scratch} {R : Slice UInt32} {i : Int64} {xs : Slice UInt8} (g : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : ¬ xs.data[i.toInt.toNat]! = 0) :
    (conv R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! : Int64).toInt ≤ (conv (R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! + lenOf xs.data[i.toInt.toNat]!) : Int64).toInt := by
  have := (room_of g f h0 h z).2.2.2.2.2.2.2.1
  simp only [conv32_i, conv8_i, Int.toNat_natCast]; exact Int.ofNat_le.2 (by rw [this]; exact Nat.le_add_right ..)
theorem room_fits {s : Scratch} {R : Slice UInt32} {i : Int64} {xs : Slice UInt8} (g : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : ¬ xs.data[i.toInt.toNat]! = 0) :
    (conv (R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! + lenOf xs.data[i.toInt.toNat]!) : Int64).toInt ≤ (s.dt.single.data.size : Int) := by
  obtain ⟨-, -, -, -, -, a, -, b, c⟩ := room_of g f h0 h z
  simp only [conv32_i, conv8_i, Int.toNat_natCast]; omega
theorem down {i n : Int64} {b : Nat} (h : i < n) (e : (n.toInt - i.toInt).toNat = b) : (n.toInt - (i + 1).toInt).toNat < b := by
  rw [next_lt h]; rw [Int64.lt_iff_toInt_lt] at h; omega
theorem fours_of {w : Nat} {t : Slice dEntrySingle} (h : t.data.size = 2 ^ (w - 1)) (h1 : 1 ≤ w) : fours t := by
  change _ % 4 = 0 ∨ _ < 4
  rw [h]
  by_cases a : w = 1
  · subst a; exact Or.inr (by decide)
  by_cases b : w = 2
  · subst b; exact Or.inr (by decide)
  · obtain ⟨m, rfl⟩ : ∃ m, w = m + 3 := ⟨w - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, Nat.pow_add]; exact Or.inl (Nat.mul_mod_left ..)
theorem fours_next {s : Scratch} {R : Slice UInt32} {i : Int64} {xs : Slice UInt8} {t : Slice dEntrySingle} (g : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : ¬ xs.data[i.toInt.toNat]! = 0)
    (l : (t.data.size : Int) = (conv (R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! + lenOf xs.data[i.toInt.toNat]!) : Int64).toInt - (conv R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! : Int64).toInt) : fours t := by
  obtain ⟨a, -, -, -, -, -, -, b, -⟩ := room_of g f h0 h z
  simp only [conv32_i, conv8_i, Int.toNat_natCast, b] at l
  exact fours_of (w := (xs.data[i.toInt.toNat]!).toNat) (by omega) a
theorem entry_of {L w : UInt8} {i : Int64} (h1 : 1 ≤ w.toNat) (h : w.toNat ≤ L.toNat) (hL : L.toNat ≤ 11) (h0 : 0 ≤ i.toInt) (hi : i.toInt < 256) :
    (conv (L + 1 - w) ||| (conv i : UInt16) <<< 8 : UInt16).toNat = L.toNat + 1 - w.toNat + 256 * i.toInt.toNat := by
  have a : (L + 1 : UInt8).toNat = L.toNat + 1 := by rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl]; omega
  have b : (L + 1 - w : UInt8).toNat = L.toNat + 1 - w.toNat := by rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; omega), a]
  have c : ((conv i : UInt16) <<< 8).toNat = i.toInt.toNat <<< 8 := by
    rw [UInt16.toNat_shiftLeft, convi_16 h0 (by omega), show UInt16.toNat 8 % 16 = 8 from rfl, Nat.shiftLeft_eq]; omega
  rw [UInt16.toNat_or, conv8_16, b, c, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by omega), Nat.shiftLeft_eq]; omega
theorem laid_step {s : Scratch} {R R' : Slice UInt32} {i : Int64} {xs : Slice UInt8} {T r : Slice dEntrySingle} (g : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : ¬ xs.data[i.toInt.toNat]! = 0) (hn : (s.symbolLen.toNat : Int) ≤ 256)
    (l1 : R'.data.size = R.data.size) (e1 : ∀ k : Nat, R'.data[k]! = if k = (conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat then R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! + lenOf xs.data[i.toInt.toNat]! else R.data[k]!)
    (l2 : T.data.size = s.dt.single.data.size) (e2 : ∀ k : Nat, T.data[k]! = if (conv R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! : Int64).toInt.toNat ≤ k ∧ k < (conv (R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! + lenOf xs.data[i.toInt.toNat]!) : Int64).toInt.toNat
      then r.data[k - (conv R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! : Int64).toInt.toNat]! else s.dt.single.data[k]!)
    (l3 : (r.data.size : Int) = (conv (R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! + lenOf xs.data[i.toInt.toNat]!) : Int64).toInt - (conv R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! : Int64).toInt)
    (a : all r { entry := (conv (s.actualTableLog + 1 - xs.data[i.toInt.toNat]!) : UInt16) ||| (conv i : UInt16) <<< 8 }) :
    laid { symbolLen := s.symbolLen, actualTableLog := s.actualTableLog, dt := { single := T }, huffWeight := s.huffWeight, prevTable := s.prevTable, prevTableLog := s.prevTableLog, canRestore := s.canRestore } R' (i + 1) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := room_of g f h0 h z
  obtain ⟨b, c⟩ := weight_at f h0 h
  have g : Laid s.actualTableLog.toNat (wsOf s) (ns R) (es s.dt.single) i.toInt.toNat := g
  have e := next_lt h
  have i256 : i.toInt < 256 := by
    have := b; rw [wsOf, List.length_take] at this; omega
  have v := entry_of (i := i) r1 r3 r4 h0 i256
  simp only [conv32_i', conv8_i, Int.toNat_natCast] at e1 e2 l3
  change Laid s.actualTableLog.toNat (wsOf s) (ns R') (es T) (i + 1).toInt.toNat
  rw [e, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]
  refine g.step (v := s.actualTableLog.toNat + 1 - (xs.data[i.toInt.toNat]!).toNat + 256 * i.toInt.toNat) b (by rw [c]; omega) ⟨by simp [l1], by simp [l2]⟩ (by rw [c]) (by omega) (fun j => ?_) (fun x => ?_)
  · rw [c]
    by_cases q : j < 16
    · rw [get_ns (by omega), get_ns (by omega), e1]; split
      · rename_i q'; subst q'; exact r8
      · rfl
    · rw [get_out (by omega), get_out (by omega), ite_eq_right (by omega)]
  · rw [c, get_es, get_es, get_ns (by omega), e2, r8]
    by_cases q : (R.data[(xs.data[i.toInt.toNat]!).toNat]!).toNat ≤ x ∧ x < (R.data[(xs.data[i.toInt.toNat]!).toNat]!).toNat + 2 ^ ((xs.data[i.toInt.toNat]!).toNat - 1)
    · rw [ite_eq_left q, ite_eq_left q, a _ (by omega)]; exact v
    · rw [ite_eq_right q, ite_eq_right q]
/-! ### The code for an encoder -/
theorem conv32_16 (x : UInt32) : (conv x : UInt16).toNat = x.toNat % 65536 := by
  simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]
  omega
theorem keyed_start {s : Scratch} {t : Slice cTableEntry} : keyed s t 0 := fun k hk => absurd hk (Nat.not_lt_zero k)
theorem keyed_at {s : Scratch} {t u : Slice cTableEntry} {i : Int64} {xs : Slice UInt8} {x : cTableEntry} (g : keyed s t i) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (e : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then x else t.data[k]!)
    (n : Zstd.Written.Key s.actualTableLog.toNat (wsOf s) i.toInt.toNat x.nBits.toNat x.val.toNat) : keyed s u (i + 1) := by
  intro k hk
  rw [next_lt h] at hk
  rw [e]
  by_cases q : k = i.toInt.toNat
  · rw [ite_eq_left q, q]; exact n
  · rw [ite_eq_right q]; exact g k (by omega)
theorem keyed_skip {s : Scratch} {t u : Slice cTableEntry} {i : Int64} {xs : Slice UInt8} (g : keyed s t i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : xs.data[i.toInt.toNat]! = 0)
    (e : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { val := 0, nBits := 0 } else t.data[k]!) : keyed s u (i + 1) :=
  keyed_at g h0 h e (.none (by rw [(weight_at f h0 h).2, z]; rfl))
theorem keyed_step {s : Scratch} {R : Slice UInt32} {D : Slice dEntrySingle} {t u : Slice cTableEntry} {i : Int64} {xs : Slice UInt8} (g : keyed s t i) (l : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h0 : 0 ≤ i.toInt) (h : i < xs.len) (z : ¬ xs.data[i.toInt.toNat]! = 0) (hn : (s.symbolLen.toNat : Int) ≤ 256)
    (e : ∀ k : Nat, u.data[k]! = if k = i.toInt.toNat then { val := conv (if (xs.data[i.toInt.toNat]! - 1).toNat < 32 then R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! >>> UInt32.ofNat (xs.data[i.toInt.toNat]! - 1).toNat else 0), nBits := conv ((conv (s.actualTableLog + 1 - xs.data[i.toInt.toNat]!) : UInt16) ||| (conv i : UInt16) <<< 8) } else t.data[k]!) :
    keyed { symbolLen := s.symbolLen, actualTableLog := s.actualTableLog, dt := { single := D }, huffWeight := s.huffWeight, prevTable := s.prevTable, prevTableLog := s.prevTableLog, canRestore := s.canRestore } u (i + 1) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := room_of l f h0 h z
  obtain ⟨b, c⟩ := weight_at f h0 h
  have i256 : i.toInt < 256 := by have := b; rw [wsOf, List.length_take] at this; omega
  have v := entry_of (i := i) r1 r3 r4 h0 i256
  have K := Zstd.Written.laid_key (show Laid s.actualTableLog.toNat (wsOf s) (ns R) (es s.dt.single) i.toInt.toNat from l) b (by rw [c]; omega)
  rw [c, get_ns (by omega)] at K
  obtain ⟨k1, k2⟩ := K
  have p : 2 ^ s.actualTableLog.toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) r4
  refine keyed_at (s := s) g h0 h e ?_
  have w1 : (xs.data[i.toInt.toNat]! - 1).toNat = (xs.data[i.toInt.toNat]!).toNat - 1 := UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact r1)
  have e1 : (conv ((conv (s.actualTableLog + 1 - xs.data[i.toInt.toNat]!) : UInt16) ||| (conv i : UInt16) <<< 8) : UInt8).toNat = s.actualTableLog.toNat + 1 - (xs.data[i.toInt.toNat]!).toNat := by rw [conv16_8, v]; omega
  have e2 : (conv (if (xs.data[i.toInt.toNat]! - 1).toNat < 32 then R.data[(conv xs.data[i.toInt.toNat]! : Int64).toInt.toNat]! >>> UInt32.ofNat (xs.data[i.toInt.toNat]! - 1).toNat else 0) : UInt16).toNat =
      (R.data[(xs.data[i.toInt.toNat]!).toNat]!).toNat / 2 ^ ((xs.data[i.toInt.toNat]!).toNat - 1) := by
    rw [ite_eq_left (by omega), conv32_16, conv8_i, Int.toNat_natCast, UInt32.toNat_shiftRight, UInt32.toNat_ofNat', w1, Nat.mod_eq_of_lt (a := (xs.data[i.toInt.toNat]!).toNat - 1) (by omega), Nat.mod_eq_of_lt (a := (xs.data[i.toInt.toNat]!).toNat - 1) (by omega), Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  show Zstd.Written.Key _ _ _ (conv _ : UInt8).toNat (conv _ : UInt16).toNat
  rw [e1, e2]; exact k2
theorem keyed_end {s : Scratch} {R : Slice UInt32} {t r : Slice cTableEntry} {i : Int64} {xs w x : Slice UInt8} (g : keyed s t i) (l : laid s R i) (f : firsts s.huffWeight s.symbolLen xs) (h : ¬ i < xs.len) (T : taken w s x) (hn : (s.symbolLen.toNat : Int) ≤ 256) (hw : (s.huffWeight.data.size : Int) = 256) (ht : (t.data.size : Int) = 256)
    (hp : (s.prevTableLog.toNat : Int) = s.actualTableLog.toNat) (hc : ¬ s.canRestore = true) (hr : firstKeys t s.symbolLen r) : coded { symbolLen := s.symbolLen, actualTableLog := s.actualTableLog, dt := s.dt, huffWeight := s.huffWeight, prevTable := r, prevTableLog := s.prevTableLog, canRestore := s.canRestore } := by
  have l : Laid s.actualTableLog.toNat (wsOf s) (ns R) (es s.dt.single) i.toInt.toNat := l
  rw [Int64.lt_iff_toInt_lt, len_int] at h
  have lw : (wsOf s).length = s.symbolLen.toNat := by rw [wsOf, List.length_take, List.length_map, Array.length_toList]; omega
  have a : (wsOf s).length ≤ i.toInt.toNat := by rw [wsOf, ← f.nb, nb_len]; omega
  have hr : r.data.toList = t.data.toList.take s.symbolLen.toNat := hr
  obtain ⟨_, _, _, -, C, -, -⟩ := T
  have K := Zstd.Written.keys_code (lens := r.data.toList.map (·.nBits.toNat)) (vals := r.data.toList.map (·.val.toNat)) l.all C (by omega) (by rw [hr, List.length_map, List.length_take, Array.length_toList]; omega) fun k hk => by
    have q := g k (by omega)
    have tk : k < t.data.size := by omega
    rw [getElem!_pos t.data k tk] at q
    rw [hr, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simpa using tk)]
    simpa using q
  have hp : s.prevTableLog = s.actualTableLog := UInt8.toNat_inj.1 (Int.ofNat_inj.1 hp)
  exact ⟨hp, Bool.eq_false_iff.2 hc, K.1, by rw [hp]; exact K.2⟩
theorem keyed_in {s : Scratch} {t : Slice cTableEntry} {i : Int64} {xs : Slice UInt8} (f : firsts s.huffWeight s.symbolLen xs) (h : i < xs.len) (hn : (s.symbolLen.toNat : Int) ≤ 256) (ht : (t.data.size : Int) = 256) : i.toInt < (t.data.size : Int) := by
  rw [Int64.lt_iff_toInt_lt, len_int] at h
  have l : xs.data.size ≤ s.symbolLen.toNat := by rw [← nb_len, f.nb, List.length_take]; omega
  omega
theorem made_with {s : Scratch} {p : Slice cTableEntry} {l : UInt8} {c : Bool} (h : made s) : made { symbolLen := s.symbolLen, actualTableLog := s.actualTableLog, dt := s.dt, huffWeight := s.huffWeight, prevTable := p, prevTableLog := l, canRestore := c } := h
theorem taken_with {w x : Slice UInt8} {s : Scratch} {p : Slice cTableEntry} {l : UInt8} {c : Bool} (h : taken w s x) : taken w { symbolLen := s.symbolLen, actualTableLog := s.actualTableLog, dt := s.dt, huffWeight := s.huffWeight, prevTable := p, prevTableLog := l, canRestore := c } x := h
end huffgo
