import Zstd.Huff4.Done
/-! The outer loop: how many groups fit in the output and in what is left of every stream. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Huff4
open Zstd.Asm Zstd.Huff

/-- The registers of the outer loop: the number of groups, and the context. -/
def rk : V → R | .arm64 => .f4 | _ => .r13
def rc : V → R | .bmi2 => .r12 | _ => .cx
/-- What the outer loop leaves as it is. -/
structure Keep (v : V) (s s' : St) : Prop where
  peek : s'.get (rp v) = s.get (rp v)
  tbl : s'.dx = s.dx
  op : ∀ x, s'.get (ro v x) = s.get (ro v x)
  ip : ∀ x, s'.get (ri x) = s.get (ri x)
  bits : ∀ x, s'.get (rb v x) = s.get (rb v x)
  m0 : s'.m0 = s.m0
  m1 : s'.m1 = s.m1
  m2 : s'.m2 = s.m2
  m3 : s'.m3 = s.m3
  m4 : s'.m4 = s.m4
/-- Proves it of a block. -/
local macro "keep" h:ident g:ident : tactic => `(tactic| exact ⟨rfl, rfl, by intro x; cases x <;> first | rfl | exact Eq.symm $h, by intro x; cases x <;> first | rfl | exact Eq.symm $h,
  by intro x; cases x <;> rfl, by first | rfl | exact Eq.symm $g, rfl, rfl, rfl, rfl⟩)

variable {W : World} {T : Table} {z : Z} {N n e lim cap : Nat} {p st : S → Nat} {M0 M1 M2 M3 M4 : Nat → Byte} {v : V} {k : Nat} {J o c : S → Nat} {Q : St → Prop} {s s' : St}
  {rest : List (Ln Lab)} {code' : Lab → List (Ln Lab)}

theorem At.keep (h : At W T N n e p M0 M1 M2 M3 M4 v k J o c s) (q : Keep v s s') : At W T N n e p M0 M1 M2 M3 M4 v k J o c s' := by
  obtain ⟨h1, h2, m0, m1, m2, m4, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨q1, q2, q3, q4, q5, n0, n1, n2, n3, n4⟩ := q
  exact ⟨q1.trans h1, q2.trans h2, n0.trans m0, n1.trans m1, n2.trans m2, n4.trans m4, fun x => (q3 x).trans (h3 x), fun x => (q4 x).trans (h4 x),
    fun x => (q5 x).trans (h5 x), h6, h7, by rw [n3]; exact h8, by rw [n3]; exact h9⟩

def roomc (v : V) : List (Ln Lab) := match v with
  | .arm64 => [.i (.arg .cx 0), .i (.ld 8 .f4 ⟨.k0, .cx, none, 48, 0, .x1⟩), .i (.subs .f4 .f4 (.r .bx)), .jcc .le .done]
  | v => [.i (.arg (rc v) 0), .i (.ld 8 .r13 ⟨.k0, rc v, none, 48, 0, .x1⟩), .i (.subs .r13 .r13 (.r .bx)), .jcc .le .done]
/-- The groups that stream `i` has room for. -/
def clampc (v : V) (i : S) : List (Ln Lab) := match v with
  | .arm64 => [.i (.mov .r14 (.r (ri i))), .i (.ld 8 .t2 ⟨.k0, .cx, none, 56, 0, .x1⟩), .i (.sub .r14 .r14 (.r .t2)), .i (.shr .r14 .r14 3), .i (.cmp .r14 (.r .f4)),
      .i (.csel .b .f4 .r14 .f4)]
  | v => [.i (.mov .r14 (.r (ri i))), .i (.subm .r14 ⟨.k0, rc v, none, 56, 0, .x1⟩), .i (.shr .r14 .r14 3), .i (.cmp .r14 (.r .r13)), .i (.csel .b .r13 .r14 .r13)]
def lastc (v : V) (z : Z) : List (Ln Lab) := match v with
  | .arm64 => [.i (.tst .f4), .jcc .e .done, .i (.mov .t2 (.i z.n)), .i (.mul .f4 .f4 (.r .t2)), .i (.add .f4 .f4 (.r .bx)), .jmp .inner_loop]
  | _ => [.i (.tst .r13), .jcc .e .done, .i (.mul .r13 .r13 (.i z.n)), .i (.add .r13 .r13 (.r .bx)), .i (.mov .f4 (.r .r13)), .jmp .inner_loop]
theorem outer_eq (v : V) (z : Z) : code v z .outer_loop = roomc v ++ (.i (.shr (rk v) (rk v) z.sh) ::
    (clampc v .s0 ++ (clampc v .s1 ++ (clampc v .s2 ++ (clampc v .s3 ++ lastc v z))))) := by cases v <;> cases z <;> rfl
theorem ite_min {a b : Nat} : (if a < b then a else b) = min b a := by split <;> omega

theorem clamp (i : S) {x b o : Nat} (hx : s.get (rk v) = x) (hc : s.get (rc v) = W.base .k0) (hi : s.get (ri i) = b + o) (e : le s.m0 (W.base .k0 + 56) 8 = b)
    (l0 : W.len .k0 = 96) (u0 : W.base .k0 + W.len .k0 < 281474976710656) (u4 : b + o < 281474976710656)
    (go : ∀ s', Keep v s s' → s'.get (rc v) = W.base .k0 → s'.get (rk v) = min x (o / 8) → Run code' W Q rest s') : Run code' W Q (clampc v i ++ rest) s := by
  have a : b + o - b = o := by omega
  cases i <;> cases v <;> dsimp only [rk, rc, ri, St.get] at hx hc hi <;> simp only [clampc, rc, ri, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hx, hc, hi, e, a, holds, Option.some.injEq, decide_eq_true_eq, ite_min])
    exact go _ (by keep hi hi) (by first | rfl | exact hc) rfl

theorem head (A : Ptr W n lim st M0 M1) (hm : s.m0 = M0) (hop : s.get (ro v .s0) = W.base .k3 + k) (l0 : W.len .k0 = 96) (u0 : W.base .k0 + W.len .k0 < 281474976710656)
    (u3 : W.base .k3 + lim < 281474976710656) (hk : k ≤ lim)
    (stop : lim - k = 0 → ∀ s', Keep v s s' → Run code' W Q (code' .done) s')
    (go : ∀ s', Keep v s s' → s'.get (rc v) = W.base .k0 → s'.get (rk v) = lim - k → Run code' W Q rest s') : Run code' W Q (roomc v ++ rest) s := by
  have a : W.base .k3 + lim - (W.base .k3 + k) = lim - k := by omega
  have a0 := A.arg; have a1 := A.lim
  cases v <;> dsimp only [ro, St.get] at hop <;> simp only [roomc, rc, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hm, hop, a0, a1, a])
    refine Run.br _ rfl (fun q => ?_) fun q => ?_ <;> rw [slt_nn (by omega) (by omega)] at q <;>
      simp only [Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at q
    · exact stop (by omega) _ (by keep hop hm)
    · exact go _ (by keep hop hm) rfl rfl

theorem last {x : Nat} (hx : s.get (rk v) = x) (hop : s.get (ro v .s0) = W.base .k3 + k) (u : W.base .k3 + k + x * z.n < 281474976710656) (_ : x < 281474976710656)
    (stop : x = 0 → ∀ s', Keep v s s' → Run code' W Q (code' .done) s')
    (go : x ≠ 0 → ∀ s', Keep v s s' → s'.f4 = W.base .k3 + (k + z.n * x) → Run code' W Q (code' .inner_loop) s') : Run code' W Q (lastc v z) s := by
  have a : x * z.n + (W.base .k3 + k) = W.base .k3 + (k + z.n * x) := by rw [Nat.mul_comm]; omega
  generalize hy : x * z.n = y at *
  cases v <;> dsimp only [rk, ro, St.get] at hx hop <;> simp only [lastc] <;>
  · repeat (x1; try simp only [hx, hop, hy, a])
    refine Run.br _ rfl (fun q => ?_) fun q => ?_ <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at q
    · exact stop (by omega) _ (by keep hop hop)
    · repeat (x1; try simp only [hx, hop, hy, a])
      exact .jmp (go (by omega) _ (by keep hop hop) rfl)

set_option maxHeartbeats 1000000 in
/-- The outer loop. -/
theorem outer_loop (G : Fx W T z N n e lim cap M2 M4) (A : Ptr W n lim st M0 M1) (go : ∀ k o c u, Fin W T z N n e lim p st M0 M1 M3 k o c u → Q u) :
    ∀ d k o c s, lim - k = d → k ≤ lim → (∀ i, c i ≤ 7) → At W T N n e p M0 M1 M2 M3 M4 v k (fun _ => 0) o c s → Run (code v z) W Q (code v z .outer_loop) s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro k o c s hd hk hc h
  have sh : z.n ≤ 2 ^ z.sh := by cases z <;> decide
  have np : 0 < z.n := by cases z <;> decide
  have sp : 0 < 2 ^ z.sh := Nat.pow_pos (by decide)
  have u0 := G.hi .k0; have u3 := G.hi .k3; have u4 := G.hi .k4; have l3 := G.l3; have l4 := G.l4; have q1 := G.le; have q2 := G.room
  have op := h.op .s0; simp only [S.n, Nat.mul_zero, Nat.add_zero] at op
  have ol := h.ol
  have fin := fun hs s' (q : Keep v s s') => done G (Q := Q) A hk hs hc (h.keep q) (go k o c)
  rw [outer_eq]
  refine head A h.m0 op G.l0 u0 (by omega) hk (fun q => fin (.inl (by omega))) fun s1 k1 c1 x1 => ?_
  have h1 := h.keep k1
  have shift : ∀ {rest : List (Ln Lab)} {s : St} {x : Nat}, s.get (rk v) = x → x < 281474976710656 →
      (∀ s', Keep v s s' → s'.get (rc v) = s.get (rc v) → s'.get (rk v) = x / 2 ^ z.sh → Run (code v z) W Q rest s') →
      Run (code v z) W Q (.i (.shr (rk v) (rk v) z.sh) :: rest) s := by
    intro rest s x hx _ go
    cases v <;> dsimp only [rk, St.get] at hx <;> (refine Run.i trivial (go _ (by keep hx hx) rfl ?_)) <;> simp only [rk, next, St.get, St.set, St.fl, hx]
  refine shift x1 (by omega) fun s2 k2 c2 x2 => ?_
  have h2 := h1.keep k2; rw [c1] at c2
  have lo := fun {s'} (h : At W T N n e p M0 M1 M2 M3 M4 v k (fun _ => 0) o c s') => show le s'.m0 (W.base .k0 + 56) 8 = W.base .k4 by rw [h.m0]; exact A.low
  refine clamp .s0 (b := W.base .k4) (o := o .s0) x2 c2 (h2.ip .s0) (lo h2) G.l0 u0 (by have := ol .s0; omega) fun s3 k3 c3 x3 => ?_
  have h3 := h2.keep k3
  refine clamp .s1 (b := W.base .k4) (o := o .s1) x3 c3 (h3.ip .s1) (lo h3) G.l0 u0 (by have := ol .s1; omega) fun s4 k4 c4 x4 => ?_
  have h4 := h3.keep k4
  refine clamp .s2 (b := W.base .k4) (o := o .s2) x4 c4 (h4.ip .s2) (lo h4) G.l0 u0 (by have := ol .s2; omega) fun s5 k5 c5 x5 => ?_
  have h5 := h4.keep k5
  refine clamp .s3 (b := W.base .k4) (o := o .s3) x5 c5 (h5.ip .s3) (lo h5) G.l0 u0 (by have := ol .s3; omega) fun s6 k6 c6 x6 => ?_
  have h6 := h5.keep k6
  have op6 := h6.op .s0; simp only [S.n, Nat.mul_zero, Nat.add_zero] at op6
  have dl := Nat.div_mul_le_self (lim - k) (2 ^ z.sh)
  generalize hx : min (min (min (min ((lim - k) / 2 ^ z.sh) (o .s0 / 8)) (o .s1 / 8)) (o .s2 / 8)) (o .s3 / 8) = x at x6
  have xl : x ≤ (lim - k) / 2 ^ z.sh := by omega
  have xn : x * z.n ≤ lim - k := Nat.le_trans (Nat.mul_le_mul xl sh) dl
  have xb : x ≤ lim - k := Nat.le_trans xl (Nat.div_le_self ..)
  refine last x6 op6 (by omega) (by omega) (fun q s' k' => ?_) fun q s' k' f' => ?_
  · refine done G (Q := Q) A hk ?_ hc (h6.keep k') (go k o c)
    by_cases r : (lim - k) / 2 ^ z.sh = 0
    · exact .inl ((Nat.div_eq_zero_iff_lt sp).mp r)
    · refine .inr ?_
      by_cases r0 : o .s0 < 8
      · exact ⟨_, r0⟩
      by_cases r1 : o .s1 < 8
      · exact ⟨_, r1⟩
      by_cases r2 : o .s2 < 8
      · exact ⟨_, r2⟩
      exact ⟨.s3, by omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    rw [Nat.mul_comm] at xn
    exact inner_loop G (k := k) (fun k' o c s a b hc h => ih (lim - k') (by omega) k' o c s rfl b hc h) m k o c s' (Nat.le_refl _) hc (h6.keep k') f' (by omega)
      (fun i => by cases i <;> omega)
end Zstd.Huff4
