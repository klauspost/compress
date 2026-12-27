import Zstd.Huff.Fn
import Zstd.Huff4.Loop
/-! What the function leaves, and its last block. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Huff4
open Zstd.Asm Zstd.Huff
variable {W : World} {T : Table} {z : Z} {N n e lim cap : Nat} {p : S → Nat} {M0 M1 M2 M3 M4 : Nat → Byte} {v : V} {k : Nat} {J o c : S → Nat} {Q : St → Prop} {s : St}

/-- `a - b` as the CPU computes it. -/
def off (a b : Nat) : Nat := (((a : Int) - (b : Int)) % W64).toNat
theorem off_eq {b x y : Nat} : (((b + x : Nat) : Int) - ((b + y : Nat) : Int)) % W64 = ((x : Int) - (y : Int)) % W64 := by omega
theorem off_lt (a b : Nat) : off a b < W64 := by unfold off; omega

/-- What the function leaves, after `k` symbols of each stream: the window of stream `i` at byte `o i` with `c i` bits consumed, and the structures. Its
Go bit reader has `st i` as its byte 0. The loop stops when there is no room for another group, or when a window is less than 8 bytes from the start. -/
structure Fin (W : World) (T : Table) (z : Z) (N n e lim : Nat) (p st : S → Nat) (M0 M1 M3 : Nat → Byte) (k : Nat) (o c : S → Nat) (u : St) : Prop where
  room : k ≤ lim
  stop : lim - k < 2 ^ z.sh ∨ ∃ i, o i < 8
  cl : ∀ i, c i ≤ 7
  ol : ∀ i, o i + 8 ≤ n
  at' : ∀ i, 8 * o i + 64 - c i = pos T N (p i) k
  out : ∀ i a, a < k → u.m3 (W.base .k3 + e * i.n + a) = BitVec.ofNat 8 (sym T N (p i) a)
  rest : ∀ a, (∀ i : S, a < e * i.n ∨ e * i.n + k ≤ a) → u.m3 (W.base .k3 + a) = M3 (W.base .k3 + a)
  m0 : u.m0 = put M0 (W.base .k0 + 40) 8 (byteOf (k * 4))
  ro : ∀ i : S, le u.m1 (W.base .k1 + 48 * i.n + 24) 8 = off (o i) (st i)
  rv : ∀ i : S, le u.m1 (W.base .k1 + 48 * i.n + 32) 8 = scont N (o i) (c i)
  m1 : ∀ a, (∀ i : S, a < W.base .k1 + 48 * i.n + 24 ∨ W.base .k1 + 48 * i.n + 40 ≤ a) → u.m1 a = M1 a

/-- The structures that the pointers lead to. -/
structure Ptr (W : World) (n lim : Nat) (st : S → Nat) (M0 M1 : Nat → Byte) : Prop where
  arg : W.arg 0 = W.base .k0
  br : le M0 (W.base .k0) 8 = W.base .k1
  out : le M0 (W.base .k0 + 16) 8 = W.base .k3
  lim : le M0 (W.base .k0 + 48) 8 = W.base .k3 + lim
  low : le M0 (W.base .k0 + 56) 8 = W.base .k4
  src : ∀ i : S, le M1 (W.base .k1 + 48 * i.n) 8 = W.base .k4 + st i

/-- The registers of the context and the bit readers in the last block, and what it uses besides. -/
def dc : V → R | .bmi2 => .cx | _ => .ax
def db : V → R | .bmi2 => .dx | _ => .cx
def dt : V → S → R | .bmi2, .s0 => .si | .bmi2, _ => .ax | _, _ => .dx
/-- The block writes the place and the value of stream `i` back. -/
def putc (v : V) (i : S) : List (Ln Lab) := match v with
  | .arm64 => [.i (.ld 8 .t2 ⟨.k1, .cx, none, 48 * i.n, 0, .x1⟩), .i (.sub (ri i) (ri i) (.r .t2)), .i (.st 8 ⟨.k1, .cx, none, 48 * i.n + 24, 0, .x1⟩ (ri i)),
      .i (.st 8 ⟨.k1, .cx, none, 48 * i.n + 32, 0, .x1⟩ (rb v i))]
  | v => [.i (.mov (dt v i) (.r (ri i))), .i (.subm (dt v i) ⟨.k1, db v, none, 48 * i.n, 0, .x1⟩), .i (.st 8 ⟨.k1, db v, none, 48 * i.n + 24, 0, .x1⟩ (dt v i)),
      .i (.st 8 ⟨.k1, db v, none, 48 * i.n + 32, 0, .x1⟩ (rb v i))]
def headc (v : V) : List (Ln Lab) := [.i (.arg (dc v) 0), .i (.ld 8 (db v) ⟨.k0, dc v, none, 0, 0, .x1⟩)]
def footc (v : V) : List (Ln Lab) := (match v with
  | .arm64 => [.i (.ld 8 .t2 ⟨.k0, .ax, none, 16, 0, .x1⟩), .i (.sub .bx .bx (.r .t2))]
  | v => [.i (.subm .bx ⟨.k0, dc v, none, 16, 0, .x1⟩)]) ++ [.i (.shl .bx .bx 2), .i (.st 8 ⟨.k0, dc v, none, 40, 0, .x1⟩ .bx), .ret]
theorem done_eq (v : V) (z : Z) : code v z .done = headc v ++ (putc v .s0 ++ (putc v .s1 ++ (putc v .s2 ++ (putc v .s3 ++ footc v)))) := by
  cases v <;> cases z <;> rfl

/-- The registers that the rest of the block needs, from stream `m` on. -/
structure Need (W : World) (N : Nat) (o c : S → Nat) (v : V) (k m : Nat) (s : St) : Prop where
  ctx : s.get (dc v) = W.base .k0
  br : s.get (db v) = W.base .k1
  op : s.bx = W.base .k3 + k
  ip : ∀ i : S, m ≤ i.n → s.get (ri i) = W.base .k4 + o i
  bits : ∀ i : S, m ≤ i.n → s.get (rb v i) = scont N (o i) (c i)

variable {code' : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {st : S → Nat}
set_option maxHeartbeats 1000000 in
theorem store (i : S) (h : Need W N o c v k i.n s) (e : le s.m1 (W.base .k1 + 48 * i.n) 8 = W.base .k4 + st i) (l1 : W.len .k1 = 192) (w1 : W.wr .k1 = true)
    (u1 : W.base .k1 + W.len .k1 < 281474976710656)
    (go : ∀ s', Need W N o c v k (i.n + 1) s' → s'.m0 = s.m0 → s'.m3 = s.m3 →
      s'.m1 = put (put s.m1 (W.base .k1 + (48 * i.n + 24)) 8 (byteOf (off (o i) (st i)))) (W.base .k1 + (48 * i.n + 32)) 8 (byteOf (scont N (o i) (c i))) →
      Run code' W Q rest s') : Run code' W Q (putc v i ++ rest) s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have p := h4 i (Nat.le_refl _); have b := h5 i (Nat.le_refl _)
  have p1 := fun q => h4 .s1 q; have p2 := fun q => h4 .s2 q; have p3 := fun q => h4 .s3 q
  have b1 := fun q => h5 .s1 q; have b2 := fun q => h5 .s2 q; have b3 := fun q => h5 .s3 q
  clear h4 h5
  cases i <;> cases v <;> simp only [dc, db, rb, ri, St.get, S.n, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, Nat.add_zero, forall_const] at * <;>
    simp only [putc, db, dt, ri, rb, S.n, Nat.reduceMul, Nat.reduceAdd, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [h2, p, b, e, off_eq])
    refine go _ ⟨h1, by first | rfl | exact h2, h3, fun x q => ?_, fun x q => ?_⟩ rfl rfl rfl <;> cases x <;>
      first
        | exact absurd q (by decide)
        | assumption
        | rfl

/-- The last block. -/
theorem done (G : Fx W T z N n e lim cap M2 M4) (A : Ptr W n lim st M0 M1) (hk : k ≤ lim) (hs : lim - k < 2 ^ z.sh ∨ ∃ i, o i < 8)
    (hc : ∀ i, c i ≤ 7) (h : At W T N n e p M0 M1 M2 M3 M4 v k (fun _ => 0) o c s) (go : ∀ u, Fin W T z N n e lim p st M0 M1 M3 k o c u → Q u) :
    Run (code v z) W Q (code v z .done) s := by
  obtain ⟨h1, h2, m0, m1, m2, m4, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨a0, a1, a2, -, -, a3⟩ := A
  have u0 := G.hi .k0; have u1 := G.hi .k1; have u3 := G.hi .k3; have l0 := G.l0; have l1 := G.l1; have l3 := G.l3
  have w0 := G.w0; have q1 := G.le; have q2 := G.room
  have o0 := h3 .s0
  have s0 := a3 .s0; have s1 := a3 .s1; have s2 := a3 .s2; have s3 := a3 .s3
  have o4 : W.base .k3 + k - W.base .k3 = k := by omega
  rw [done_eq]
  have hd : ∀ {rest}, (∀ s', Need W N o c v k 0 s' → s'.m0 = s.m0 → s'.m1 = s.m1 → s'.m3 = s.m3 → Run (code v z) W Q rest s') → Run (code v z) W Q (headc v ++ rest) s := by
    intro rest go
    cases v <;> simp only [Zstd.Huff4.ro, St.get, S.n, Nat.mul_zero, Nat.add_zero] at o0 <;> simp only [headc, dc, db, List.cons_append, List.nil_append] <;>
    · repeat (x1; try simp only [m0, a0, a1])
      exact go _ ⟨rfl, rfl, o0, fun | .s0, _ => h4 .s0 | .s1, _ => h4 .s1 | .s2, _ => h4 .s2 | .s3, _ => h4 .s3,
        fun | .s0, _ => h5 .s0 | .s1, _ => h5 .s1 | .s2, _ => h5 .s2 | .s3, _ => h5 .s3⟩ m0.symm rfl rfl
  refine hd fun t0 n0 z0 e0 f0 => ?_
  rw [m1] at e0
  refine store .s0 n0 (by rw [e0]; exact s0) l1 G.w1 u1 fun t1 n1 z1 f1 e1 => ?_
  refine store .s1 n1 (by rw [e1, le_put_ne (by simp only [S.n]; omega), le_put_ne (by simp only [S.n]; omega), e0]; exact s1) l1 G.w1 u1 fun t2 n2 z2 f2 e2 => ?_
  refine store .s2 n2 (by rw [e2, e1]; repeat rw [le_put_ne (by simp only [S.n]; omega)]
                          rw [e0]; exact s2) l1 G.w1 u1 fun t3 n3 z3 f3 e3 => ?_
  refine store .s3 n3 (by rw [e3, e2, e1]; repeat rw [le_put_ne (by simp only [S.n]; omega)]
                          rw [e0]; exact s3) l1 G.w1 u1 fun t4 n4 z4 f4 e4 => ?_
  rw [e3, e2, e1, e0] at e4
  have z4 : t4.m0 = M0 := by rw [z4, z3, z2, z1, z0, m0]
  have f4 : t4.m3 = s.m3 := by rw [f4, f3, f2, f1, f0]
  obtain ⟨g1, g2, g3, -, -⟩ := n4
  have k4 : k * 4 % 18446744073709551616 = k * 4 := by omega
  have fin : ∀ u : St, u.m0 = put M0 (W.base .k0 + 40) 8 (byteOf (k * 4)) → u.m1 = t4.m1 → u.m3 = t4.m3 → Q u := by
    intro u i0 i1 i3
    refine go u ⟨hk, hs, hc, h7, h6, by rw [i3, f4]; exact h8, by rw [i3, f4]; exact h9, i0, fun x => ?_, fun x => ?_, fun a ha => ?_⟩
    · rw [i1, e4, Nat.add_assoc]
      cases x <;> (repeat rw [le_put_ne (by simp only [S.n]; omega)]) <;> exact le_put (off_lt ..)
    · rw [i1, e4, Nat.add_assoc]
      cases x <;> (repeat rw [le_put_ne (by simp only [S.n]; omega)]) <;> exact le_put (scont_lt ..)
    · rw [i1, e4]
      have := ha .s0; have := ha .s1; have := ha .s2; have := ha .s3
      simp only [S.n] at *
      simp only [put]; repeat rw [ite_eq_right (by omega)]
  clear hd s0 s1 s2 s3 h8 h9 h6 e4 e3 e2 e1 e0
  cases v <;> dsimp only [dc, db, St.get] at g1 g2 g3 <;> simp only [footc, dc, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [z4, g1, g2, g3, a2, o4, Nat.reducePow, k4])
    exact .ret (fin _ rfl rfl rfl)
end Zstd.Huff4
