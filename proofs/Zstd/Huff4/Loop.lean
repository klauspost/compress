import Zstd.Huff4.Symbol
/-! The end of the inner loop, and the inner loop. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Huff4
open Zstd.Asm Zstd.Huff

/-- What follows the reloads in the inner loop. -/
def bump (v : V) (z : Z) : List (Ln Lab) :=
  [.i (.add (ro v .s0) (ro v .s0) (.i z.n)), .i (.add (ro v .s1) (ro v .s1) (.i z.n)), .i (.add (ro v .s2) (ro v .s2) (.i z.n)),
    .i (.add (ro v .s3) (ro v .s3) (.i z.n)), .i (.cmp (ro v .s0) (.r .f4)), .jcc .b .inner_loop, .jmp .outer_loop]
set_option maxRecDepth 8192 in
theorem inner_eq (v : V) (z : Z) : code v z .inner_loop =
    (List.range' 0 z.n).flatMap (row v) ++ (relc v .s0 ++ (relc v .s1 ++ (relc v .s2 ++ (relc v .s3 ++ bump v z)))) := by cases v <;> cases z <;> rfl

variable {W : World} {T : Table} {z : Z} {N n e lim cap : Nat} {p : S → Nat} {M0 M1 M2 M3 M4 : Nat → Byte} {v : V} {k : Nat} {J o c : S → Nat} {Q : St → Prop} {s : St}

theorem bump_ok (G : Fx W T z N n e lim cap M2 M4) (h : At W T N n e p M0 M1 M2 M3 M4 v k (fun _ => z.n) o c s) {I : Nat} (hi : s.f4 = W.base .k3 + I)
    (room : k + z.n ≤ lim)
    (go : ∀ s', At W T N n e p M0 M1 M2 M3 M4 v (k + z.n) (fun _ => 0) o c s' → s'.f4 = W.base .k3 + I →
      (k + z.n < I → Run (code v z) W Q (code v z .inner_loop) s') ∧ (¬ k + z.n < I → Run (code v z) W Q (code v z .outer_loop) s')) :
    Run (code v z) W Q (bump v z) s := by
  obtain ⟨h1, h2, m0, m1, m2, m4, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have u3 := G.hi .k3; have l3 := G.l3; have q1 := G.le; have q2 := G.room
  have o0 := h3 .s0; have o1 := h3 .s1; have o2 := h3 .s2; have o3 := h3 .s3
  have zn : z.n ≤ 14 := by cases z <;> decide
  simp only [bump]
  generalize z.n = l at *
  cases v <;> dsimp only [ro, rp, St.get, S.n] at o0 o1 o2 o3 h1 ⊢ <;>
  · repeat x1
    refine Run.br _ rfl (fun q => (go _ ?_ ?_).1 ?_) fun q => .jmp ((go _ ?_ ?_).2 ?_) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, hi] at q <;>
      first
        | exact ⟨h1, h2, m0, m1, m2, m4, fun x => by cases x <;> dsimp only [ro, St.get, S.n] <;> omega, (fun | .s0 => h4 .s0 | .s1 => h4 .s1 | .s2 => h4 .s2 | .s3 => h4 .s3),
            (fun | .s0 => h5 .s0 | .s1 => h5 .s1 | .s2 => h5 .s2 | .s3 => h5 .s3), h6, h7, h8, h9⟩
        | exact hi
        | omega

/-- The inner loop, for `m + 1` groups. -/
theorem inner_loop (G : Fx W T z N n e lim cap M2 M4)
    (out : ∀ k' o c s, k < k' → k' ≤ lim → (∀ i, c i ≤ 7) → At W T N n e p M0 M1 M2 M3 M4 v k' (fun _ => 0) o c s → Run (code v z) W Q (code v z .outer_loop) s) :
    ∀ m k1 o c s, k ≤ k1 → (∀ i, c i ≤ 7) → At W T N n e p M0 M1 M2 M3 M4 v k1 (fun _ => 0) o c s → s.f4 = W.base .k3 + (k1 + z.n * (m + 1)) →
      k1 + z.n * (m + 1) ≤ lim → (∀ i, 8 * (m + 1) ≤ o i) → Run (code v z) W Q (code v z .inner_loop) s := by
  have np : 0 < z.n := by cases z <;> decide
  intro m
  induction m with
  | zero =>
    intro k1 o c s hk hc h hi hcap ho
    rw [inner_eq]
    refine group G (by omega) (fun c' s' b h' i' => ?_) z.n 0 c s (by omega) (fun i => by have := hc i; omega) h rfl
    have b0 := b .s0; have b1 := b .s1; have b2 := b .s2; have b3 := b .s3
    have p0 := ho .s0; have p1 := ho .s1; have p2 := ho .s2; have p3 := ho .s3
    refine reload .s0 G b0 (by omega) h' fun s0 h0 i0 => reload .s1 G (by simpa [up]) (by simp [up]; omega) h0 fun s1 h1 i1 =>
      reload .s2 G (by simpa [up]) (by simp [up]; omega) h1 fun s2 h2 i2 => reload .s3 G (by simpa [up]) (by simp [up]; omega) h2 fun s3 h3 i3 =>
      bump_ok G h3 (by rw [i3, i2, i1, i0, i']; exact hi) (by omega) fun t ht it => ⟨fun q => by omega, fun _ => ?_⟩
    exact out _ _ _ t (by omega) (by omega) (fun x => by cases x <;> simp [up] <;> omega) ht
  | succ m ih =>
    intro k1 o c s hk hc h hi hcap ho
    have e1 : z.n * (m + 1 + 1) = z.n * (m + 1) + z.n := Nat.mul_succ ..
    have e2 : z.n * (m + 1) = z.n * m + z.n := Nat.mul_succ ..
    have := Nat.zero_le (z.n * m)
    rw [inner_eq]
    refine group G (by omega) (fun c' s' b h' i' => ?_) z.n 0 c s (by omega) (fun i => by have := hc i; omega) h rfl
    have b0 := b .s0; have b1 := b .s1; have b2 := b .s2; have b3 := b .s3
    have p0 := ho .s0; have p1 := ho .s1; have p2 := ho .s2; have p3 := ho .s3
    refine reload .s0 G b0 (by omega) h' fun s0 h0 i0 => reload .s1 G (by simpa [up]) (by simp [up]; omega) h0 fun s1 h1 i1 =>
      reload .s2 G (by simpa [up]) (by simp [up]; omega) h1 fun s2 h2 i2 => reload .s3 G (by simpa [up]) (by simp [up]; omega) h2 fun s3 h3 i3 =>
      bump_ok G h3 (by rw [i3, i2, i1, i0, i']; exact hi) (by omega) fun t ht it => ⟨fun _ => ?_, fun q => by omega⟩
    exact ih _ _ _ t (by omega) (fun x => by cases x <;> simp [up] <;> omega) ht (by rw [it]; omega) (by omega) (fun x => by cases x <;> simp [up] <;> omega)

end Zstd.Huff4
