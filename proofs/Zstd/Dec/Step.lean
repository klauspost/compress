import Zstd.Dec.End
/-! One sequence: from its three numbers in memory to `match_len_ofs_ok`, which has the next one. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)

variable {W : World} {M : K → Nat → Byte} {v : V} {cnt n q S L : Nat} {w : Part → Nat} {x : Prev} {m : Nat → Byte} {Q : St → Prop} {s : St} {N c r : Nat}
  {z : Fills} {sz lim : Part → Nat}

/-- What `match_len_ofs_ok` starts from, when the format's `one` gives `y` for this sequence: if the stream did not end in it, it is the sequence `e`, which is in
memory at `q`, and everything is as in the state after it. -/
def Nx (W : World) (M : K → Nat → Byte) (Q : St → Prop) (v : V) (z : Fills) (sz lim : Part → Nat) (N n q S : Nat) (m : Nat → Byte) (y : Option (Seq × State)) : Prop :=
  ∀ s c r w x L m' (e : Seq), (r ≤ 64 → y = some (e, ⟨8 * c + 64 - r, fun p => cell p (w p), x, L⟩)) → (64 < r → c = 0 ∧ y = none) → r < 64 ∨ c = 0 ∧ r < 200 → c + 8 ≤ W.len .k7 ∨ c = 0 →
    Env W M v n q ((S + (e.ml + e.ll)) % W64) L w x m' s → Rdr v N c r s → s.get (rz v) = W.base .k7 + c → (∀ p, Okw sz lim z p (w p)) → Prev.Ok x → L < 9223372036854775808 →
    le m' q 8 = e.ll ∧ le m' (q + 8) 8 = e.ml ∧ le m' (q + 16) 8 = e.off → (∀ i, i < q → m' i = m i) → Run (code v z) W Q (code v z .match_len_ofs_ok) s

/-- From the numbers in memory on: the offset, and the checks. -/
theorem rest_ok (G : Fx W cnt) (E : Env W M v n q S L w x m s) (R : Rdr v N c r s) (hz : s.get (rz v) = W.base .k7 + c) (hq : W.base .k6 ≤ q ∧ q + 24 ≤ W.base .k6 + W.len .k6)
    (hn : n < cnt) (hx : Prev.Ok x) (hL : L < 9223372036854775808) (hw : ∀ p, Okw sz lim z p (w p)) (hr : r < 64 ∨ c = 0 ∧ r < 200) (hc : c + 8 ≤ W.len .k7 ∨ c = 0) {o ml ll e : Nat} (he : s.get (re v) = e) (h1 : e ≤ 1 → o ≤ 2) (h2 : 1 < e → 1 ≤ o)
    (h3 : 3 ≤ ml ∧ ml ≤ 131074) (h4 : ll < 131072) (h5 : o < 8589934592) (ho : le m (q + 16) 8 = o) (hm : le m (q + 8) 8 = ml) (hl : le m q 8 = ll) {y : Option (Seq × State)} {vs : Part → Nat} (v1 : vs .off = o + if e ≤ 1 then 1 else 3)
    (v2 : vs .ml = ml) (v3 : vs .ll = ll) (y1 : r ≤ 64 → y = fin vs (fun p => cell p (w p)) (8 * c + 64 - r) x L) (y2 : 64 < r → c = 0 ∧ y = none)
    (bad : y = none → ∀ u, Fr W M u → Err W cnt u → Q u) (go : Nx W M Q v z sz lim N n q S m y) : Run (code v z) W Q (code v z .skip_update) s := by
  have h6 := G.hi .k6
  refine adjust_ok E hq h6 ho hl he h1 h2 hx.1.1 hx.1.2 fun s1 a1 a2 a3 a4 K => ?_
  have E1 : Env W M v n q S L w (offset (o + if e ≤ 1 then 1 else 3) ll x).2 m s1 :=
    ⟨(K.r _ (by cases v <;> decide)).trans E.i, (K.r _ (by cases v <;> decide)).trans E.q, a2, a3, a4,
      ⟨fun p => (K.r _ (by cases v <;> cases p <;> decide)).trans (E.t.a p), fun p => (K.m _).trans (E.t.m p)⟩, fun p => (K.r _ (by cases v <;> cases p <;> decide)).trans (E.w p),
      (K.m .k1).trans E.m1, (K.m .k7).trans E.m7, (K.m .k6).trans E.m6, by have := K.m .k0; dsimp only [St.mem] at this; rw [this]; exact E.m0,
      by have := K.m .k2; dsimp only [St.mem] at this; rw [this]; exact E.m2⟩
  have R1 : Rdr v N c r s1 := R.same fun r h => K.r r (by cases v <;> revert r <;> decide)
  have z1 := (K.r (rz v) (by cases v <;> decide)).trans hz
  rw [← v1] at a1 E1
  have Vl : vs .off < W64 := by rw [v1]; split <;> omega
  have ol : (offset (vs .off) ll x).1 < W64 := by
    unfold offset; obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := hx
    split
    · dsimp only; omega
    · split <;> dsimp only <;> omega
  refine after_ok G E1 hq hn a1 hm hl h3.1 h3.2 (by omega) hL (fun h => bad ?_) fun o0 lz s2 E2 k2 => ?_
  · by_cases c : r ≤ 64
    · rw [y1 c, fin, v3, ite_eq_left h]
    · exact (y2 (by omega)).2
  · refine go s2 c r w _ (L - ll) _ ⟨ll, ml, (offset (vs .off) ll x).1⟩ (fun c => ?_) y2 hr hc E2 (R1.same fun r h => k2 r (by cases v <;> revert r <;> decide))
      ((k2 _ (by cases v <;> decide)).trans z1) hw (offset_ok hx Vl o0) (by omega) ⟨by rw [le_put_ne (by omega)]; exact hl, by rw [le_put_ne (by omega)]; exact hm, le_put ol⟩
      fun i hi => by simp only [put]; rw [ite_eq_right (by omega)]
    rw [y1 c, fin, v3, v2, ite_eq_right (by omega)]
end Zstd.Dec
