import Zstd.Dec.Read
/-! The next states: for `decode` and `decodeSync`, on each kind of processor. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)
variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St} {N c r : Nat}

/-- What the code of the next states may change, besides the states. -/
def tmq (u : U) (v : V) : List R := [rr v, .cx, rx u, ry u]
/-- What one state's step gives: the next cell, `g` cells behind the first that its cell has. -/
def nxt (W : World) (m : Nat → Byte) (p : Part) (w g : Nat) : Nat := le m (W.base (kt p) + 8 * (w / 65536 % 65536 + g)) 8

set_option maxHeartbeats 4000000 in
theorem stc_ok (u : U) (v : V) (p : Part) (hv : v ≠ .bmi2) (h : Rdr v N c r s) {w : Nat} (hw : s.get (rs v p) = w) (hb : w % 256 < 32) (hr : r < 256)
    (ht : s.get (rt u v p) = W.base (kt p)) (hl : W.len (kt p) = 4096) (hi : W.base (kt p) + 4096 < 281474976710656)
    (hn : ∀ g, g < 2 ^ (w % 256) → w / 65536 % 65536 + g < 512)
    (go : ∀ s' g, Got N c r (w % 256) g → Rdr v N c (r + w % 256) s' → s'.get (rs v p) = nxt W (s.mem (kt p)) p w g → Keep (rs v p :: tmq u v) s s' →
      Run code W Q rest s') : Run code W Q (stc u v p ++ rest) s := by
  obtain ⟨h1, rfl, rfl⟩ := h
  subst hw
  have g1 := got_shift (N := N) (c := s.get (rc v)) (r := s.get (rr v)) (show s.get (rs v p) % 256 < 64 by omega)
  have l1 := hn _ g1.lt
  rw [← h1] at g1 l1
  simp only [Nat.pow_one] at g1 l1
  cases v with
  | bmi2 => exact absurd rfl hv
  | _ =>
    cases p <;> cases u <;> dsimp only [rv, rr, rc, rs, rt, kt, St.get, St.mem] at * <;>
      simp only [stc, ldc, rx, ry, rs, rt, kt, List.cons_append, List.nil_append] <;>
    · repeat (x1; try simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.pow_zero, Nat.div_one])
      exact go _ _ g1 ⟨h1, rfl, rfl⟩ (by simp only [nxt, kt]; congr 1; omega) (by kp)
/-- BMI2's read of the bits of all three. -/
theorem tot_ok (u : U) (h : Rdr .bmi2 N c r s) {a b d : Nat} (ha : s.si % 256 = a) (hb : s.di % 256 = b) (hd : s.r8 % 256 = d) (hl : a + b + d < 64) (hr : r < 256)
    (go : ∀ s' g, Got N c r (a + b + d) g → Rdr .bmi2 N c (r + a + b + d) s' → s'.get (rx u) = g → Keep (tmq u .bmi2) s s' → Run code W Q rest s') :
    Run code W Q (tot u ++ rest) s := by
  obtain ⟨h1, rfl, rfl⟩ := h
  have e' : (((((s.si + s.di : Nat) : Int) - (0 : Nat)) % W64).toNat + s.r8) % W64 % 256 = a + b + d := by omega
  have g2 := got_rol (N := N) (c := s.get (rc .bmi2)) (r := s.get (rr .bmi2)) hl
  rw [← h1] at g2
  have b1 := fun y z i => @bz (a + b + d) y z i hl
  dsimp only [rv, rr, rc, St.get] at *
  cases u <;> simp only [tot, rx, ry, List.cons_append, List.nil_append] <;>
  · iterate 3 x1
    simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow, e']
    repeat (x1; try simp only [b1])
    exact go _ _ g2 ⟨h1, by show _ = _; dsimp only [rr, St.get]; omega, rfl⟩ rfl (by kp)

set_option maxHeartbeats 2000000 in
/-- And how one state takes its bits of them. -/
theorem stb_ok (u : U) (p : Part) {w G : Nat} (hw : s.get (rs .bmi2 p) = w) (hG : s.get (rx u) = G) (hb : w % 256 < 32)
    (ht : s.get (rt u .bmi2 p) = W.base (kt p)) (hl : W.len (kt p) = 4096) (hi : W.base (kt p) + 4096 < 281474976710656)
    (hn : ∀ g, g < 2 ^ (w % 256) → w / 65536 % 65536 + g < 512)
    (go : ∀ s', (p ≠ .ll → s'.get (rx u) = G / 2 ^ (w % 256)) → s'.get (rs .bmi2 p) = nxt W (s.mem (kt p)) p w (G % 2 ^ (w % 256)) →
      Keep [rs .bmi2 p, .cx, rx u] s s' → Run code W Q rest s') : Run code W Q (stb u p ++ rest) s := by
  subst hw hG
  have l1 := hn _ (Nat.mod_lt (s.get (rx u)) (Nat.pow_pos (by decide)))
  have b1 := fun y z i => @bz (s.get (rs .bmi2 p) % 256) y z i (by omega)
  have m6 : s.get (rs .bmi2 p) % 64 = s.get (rs .bmi2 p) % 256 := by omega
  rw [Nat.mod_mod] at b1
  cases p <;> cases u <;> dsimp only [rs, rx, rt, kt, St.get, St.mem] at * <;>
    simp only [stb, ldc, rx, rs, rt, kt, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [b1, m6, Nat.reducePow])
    exact go _ (fun h => by first | rfl | exact absurd rfl h) (by simp only [nxt, kt]; congr 1; omega) (by kp)
/-- What does not change for the reads: where the tables are, and that the cells lead to cells of them. -/
structure Tabs (u : U) (v : V) (W : World) (M : K → Nat → Byte) (s : St) : Prop where
  a : ∀ p, s.get (rt u v p) = W.base (kt p)
  m : ∀ p, s.mem (kt p) = M (kt p)
/-- A cell's word is good if its next cells are in the table. -/
structure Good (w : Nat) : Prop where
  lt : w < W64
  bits : w % 256 < 16
  next : ∀ g, g < 2 ^ (w % 256) → w / 65536 % 65536 + g < 512

/-- What a read of the three states' bits gives. -/
structure Got3 (N c r : Nat) (n g : Part → Nat) : Prop where
  lt : ∀ p, g p < 2 ^ n p
  eq : r + n .ll + n .ml + n .off ≤ 64 → Got N c r (n .ll) (g .ll) ∧ Got N c (r + n .ll) (n .ml) (g .ml) ∧ Got N c (r + n .ll + n .ml) (n .off) (g .off)

set_option maxHeartbeats 1000000 in
theorem sta_ok (u : U) (v : V) {M : K → Nat → Byte} (h : Rdr v N c r s) (T : Tabs u v W M s) {w : Part → Nat} (hw : ∀ p, s.get (rs v p) = w p) (hg : ∀ p, Good (w p)) (hr : r < 200)
    (hl : ∀ p, W.len (kt p) = 4096) (hi : ∀ k, W.base k + W.len k < 281474976710656)
    (go : ∀ s' g, Got3 N c r (fun p => w p % 256) g → Rdr v N c (r + w .ll % 256 + w .ml % 256 + w .off % 256) s' →
      (∀ p, s'.get (rs v p) = nxt W (M (kt p)) p (w p) (g p)) → Keep (rs v .ll :: rs v .ml :: rs v .off :: tmq u v) s s' → Run code W Q rest s') :
    Run code W Q (sta u v ++ rest) s := by
  have b1 := (hg .ll).bits; have b2 := (hg .ml).bits; have b3 := (hg .off).bits
  have hi' : ∀ p, W.base (kt p) + 4096 < 281474976710656 := fun p => by have := hi (kt p); rw [hl p] at this; exact this
  by_cases hv : v = .bmi2
  · subst hv
    simp only [sta, List.append_assoc]
    refine tot_ok u h (a := w .ll % 256) (b := w .ml % 256) (d := w .off % 256) (by rw [← hw]; rfl) (by rw [← hw]; rfl) (by rw [← hw]; rfl) (by omega) (by omega) fun s1 G g1 R1 x1 K1 => ?_
    obtain ⟨⟨l1, l2, l3⟩, e⟩ := g1.split
    have ks : ∀ p, s1.get (rs .bmi2 p) = s.get (rs .bmi2 p) := fun p => K1.r _ (by cases u <;> cases p <;> decide)
    have kt1 : ∀ p, s1.get (rt u .bmi2 p) = s.get (rt u .bmi2 p) := fun p => K1.r _ (by cases u <;> cases p <;> decide)
    refine stb_ok u .off ((ks _).trans (hw _)) x1 (by omega) ((kt1 _).trans (T.a _)) (hl _) (hi' _) (hg _).next fun s2 x2 y2 K2 => ?_
    refine stb_ok u .ml ((K2.r _ (by cases u <;> decide)).trans ((ks _).trans (hw _))) (x2 (by decide)) (by omega) ((K2.r _ (by cases u <;> decide)).trans ((kt1 _).trans (T.a _)))
      (hl _) (hi' _) (hg _).next fun s3 x3 y3 K3 => ?_
    refine stb_ok u .ll ((K3.r _ (by cases u <;> decide)).trans ((K2.r _ (by cases u <;> decide)).trans ((ks _).trans (hw _)))) (x3 (by decide)) (by omega)
      ((K3.r _ (by cases u <;> decide)).trans ((K2.r _ (by cases u <;> decide)).trans ((kt1 _).trans (T.a _)))) (hl _) (hi' _) (hg _).next fun s4 _ y4 K4 => ?_
    refine go s4 (fun | .ll => G / 2 ^ (w .off % 256) / 2 ^ (w .ml % 256) | .ml => G / 2 ^ (w .off % 256) % 2 ^ (w .ml % 256) | .off => G % 2 ^ (w .off % 256))
      ⟨fun | .ll => l1 | .ml => l2 | .off => l3, e⟩
      ⟨(K4.r _ (by cases u <;> decide)).trans ((K3.r _ (by cases u <;> decide)).trans ((K2.r _ (by cases u <;> decide)).trans R1.val)),
        (K4.r _ (by cases u <;> decide)).trans ((K3.r _ (by cases u <;> decide)).trans ((K2.r _ (by cases u <;> decide)).trans R1.r)),
        (K4.r _ (by cases u <;> decide)).trans ((K3.r _ (by cases u <;> decide)).trans ((K2.r _ (by cases u <;> decide)).trans R1.c))⟩
      (fun p => ?_) (((K1.mono (by cases u <;> decide)).trans (K2.mono (by cases u <;> decide))).trans ((K3.mono (by cases u <;> decide)).trans (K4.mono (by cases u <;> decide))))
    cases p
    · rw [y4, Nat.mod_eq_of_lt l1, K3.m, K2.m, K1.m, T.m]
    · rw [K4.r _ (by cases u <;> decide), y3, K2.m, K1.m, T.m]
    · rw [K4.r _ (by cases u <;> decide), K3.r _ (by cases u <;> decide), y2, K1.m, T.m]
  · have e : (sta u v : List (Ln Lab)) = stc u v .ll ++ (stc u v .ml ++ stc u v .off) := by cases v <;> first | rfl | exact absurd rfl hv
    simp only [e, List.append_assoc]
    have ds : ∀ p p', p' ≠ p → rs v p' ∉ rs v p :: tmq u v := by cases u <;> cases v <;> first | exact absurd rfl hv | (intro p p'; cases p <;> cases p' <;> decide)
    have dt : ∀ p p', rt u v p' ∉ rs v p :: tmq u v := by cases u <;> cases v <;> first | exact absurd rfl hv | (intro p p'; cases p <;> cases p' <;> decide)
    have mo : ∀ p, ∀ r, r ∈ rs v p :: tmq u v → r ∈ rs v .ll :: rs v .ml :: rs v .off :: tmq u v := by
      intro p r h; cases p <;> simp only [List.mem_cons] at h ⊢ <;> rcases h with h | h <;> simp only [h, true_or, or_true]
    refine stc_ok u v .ll hv h (hw _) (by omega) (by omega) (T.a _) (hl _) (hi' _) (hg _).next fun s1 g1 G1 R1 y1 K1 => ?_
    refine stc_ok u v .ml hv R1 ((K1.r _ (ds _ _ (by decide))).trans (hw _)) (by omega) (by omega) ((K1.r _ (dt _ _)).trans (T.a _)) (hl _) (hi' _) (hg _).next fun s2 g2 G2 R2 y2 K2 => ?_
    refine stc_ok u v .off hv R2 ((K2.r _ (ds _ _ (by decide))).trans ((K1.r _ (ds _ _ (by decide))).trans (hw _))) (by omega) (by omega)
      ((K2.r _ (dt _ _)).trans ((K1.r _ (dt _ _)).trans (T.a _))) (hl _) (hi' _) (hg _).next fun s3 g3 G3 R3 y3 K3 => ?_
    refine go s3 (fun | .ll => g1 | .ml => g2 | .off => g3) ⟨fun | .ll => G1.lt | .ml => G2.lt | .off => G3.lt, fun _ => ⟨G1, G2, G3⟩⟩ R3 (fun p => ?_)
      (((K1.mono (mo _)).trans (K2.mono (mo _))).trans (K3.mono (mo _)))
    cases p
    · rw [K3.r _ (ds _ _ (by decide)), K2.r _ (ds _ _ (by decide)), y1, T.m]
    · rw [K3.r _ (ds _ _ (by decide)), y2, K1.m, T.m]
    · rw [y3, K2.m, K1.m, T.m]
end Zstd.Dec
