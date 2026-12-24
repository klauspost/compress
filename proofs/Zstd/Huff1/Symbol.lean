import Zstd.Huff.Bits
import Zstd.Huff1.Code
/-! One symbol of the single-stream loops, and by induction a group of them, for every kind of processor and every length of a group. -/
namespace Zstd.Huff1
open Zstd.Asm Zstd.Huff

/-- What the registers are for. -/
structure Vw where
  (ctx peek tbl op lim ip ilow bits br inner : Nat)
@[reducible] def vw (v : V) (s : St) : Vw := match v with
  | .amd64 | .arm64 => ⟨s.ax, s.dx, s.bx, s.si, s.di, s.r8, s.r9, s.r10, s.r11, s.r12⟩
  | .bmi2 => ⟨s.ax, s.cx, s.dx, s.bx, s.si, s.di, s.r8, s.r9, s.r10, s.r11⟩

/-- What does not change: the regions are the context, the bit reader, the table, the output and the stream, of `n` bytes, whose number is `N`. -/
structure Fx (W : World) (T : Table) (z : Z) (N n cap : Nat) (M2 M4 : Nat → Byte) : Prop where
  v : T.Valid
  log : T.L ≤ z.log
  l0 : W.len .k0 = 64
  l1 : W.len .k1 = 48
  l2 : W.len .k2 = 2 * 2 ^ T.L
  l3 : W.len .k3 = cap
  l4 : W.len .k4 = n
  w0 : W.wr .k0 = true
  w1 : W.wr .k1 = true
  w3 : W.wr .k3 = true
  hi : ∀ k, W.base k + W.len k < 281474976710656
  tab : ∀ x, x < 2 ^ T.L → le M2 (W.base .k2 + 2 * x) 2 = T.entry x
  num : N = le M4 (W.base .k4) n

/-- After `k` symbols and then `j` of a group, of a stream that began at bit `p`: the window is at byte `o`, and `c` of its bits are consumed. -/
structure At (W : World) (T : Table) (N n cap p : Nat) (M0 M1 M2 M3 M4 : Nat → Byte) (k j o c : Nat) (r : Vw) (s : St) : Prop where
  ctx : r.ctx = W.base .k0
  peek : r.peek = 64 - T.L
  tbl : r.tbl = W.base .k2
  lim : r.lim = W.base .k3 + cap
  ilow : r.ilow = W.base .k4
  m0 : s.m0 = M0
  m1 : s.m1 = M1
  m2 : s.m2 = M2
  m4 : s.m4 = M4
  op : r.op = W.base .k3 + k
  ip : r.ip = W.base .k4 + o
  bits : r.bits = cont N o c
  br : r.br % 256 = c
  brl : r.br ≤ 256 + 65536 * j
  at' : 8 * o + 64 - c = pos T N p (k + j)
  cl : c ≤ 7 + j * T.L
  ol : o + 8 ≤ n
  out : ∀ i, i < k + j → s.m3 (W.base .k3 + i) = BitVec.ofNat 8 (sym T N p i)
  rest : ∀ i, k + j ≤ i → s.m3 (W.base .k3 + i) = M3 (W.base .k3 + i)

/-- The code of symbol `j` of a group. -/
def symc (v : V) (j : Nat) : List (Ln Lab) := match v with
  | .amd64 => [.i (.mov .cx (.r .dx)), .i (.mov .r13 (.r .r10)), .i (.shrv .r13 .r13 .cx), .i (.ld 2 .cx ⟨.k2, .bx, some .r13, 0, 0, .x2⟩),
      .i (.shlv .r10 .r10 .cx), .i (.add .r11 .r11 (.r .cx)), .i (.shr .cx .cx 8), .i (.st 1 ⟨.k3, .si, none, j, 0, .x1⟩ .cx)]
  | .bmi2 => [.i (.shrx .r12 .r9 .cx), .i (.ld 2 .r12 ⟨.k2, .dx, some .r12, 0, 0, .x2⟩), .i (.shlx .r9 .r9 .r12), .i (.add .r10 .r10 (.r .r12)),
      .i (.shr .r12 .r12 8), .i (.st 1 ⟨.k3, .bx, none, j, 0, .x1⟩ .r12)]
  | .arm64 => [.i (.shrv .r13 .r10 .dx), .i (.ld 2 .cx ⟨.k2, .bx, some .r13, 0, 0, .x2⟩), .i (.shlv .r10 .r10 .cx), .i (.add .r11 .r11 (.r .cx)),
      .i (.shr .cx .cx 8), .i (.st 1 ⟨.k3, .si, none, j, 0, .x1⟩ .cx)]

variable {W : World} {T : Table} {z : Z} {N n cap p : Nat} {M0 M1 M2 M3 M4 : Nat → Byte} {k j o c : Nat} {Q : St → Prop} {code : Lab → List (Ln Lab)}

theorem fits (h : T.L ≤ z.log) (hj : j < z.n) : j * T.L + T.L ≤ 56 := by
  have : (j + 1) * T.L ≤ z.n * z.log := Nat.mul_le_mul hj h
  rw [Nat.succ_mul] at this
  have : z.n * z.log ≤ 56 := by cases z <;> decide
  omega

theorem symbol (v : V) (G : Fx W T z N n cap M2 M4) (hj : j < z.n) (room : k + j < cap) {rest : List (Ln Lab)} {s : St}
    (h : At W T N n cap p M0 M1 M2 M3 M4 k j o c (vw v s) s)
    (go : ∀ c' s', At W T N n cap p M0 M1 M2 M3 M4 k (j + 1) o c' (vw v s') s' → (vw v s').inner = (vw v s).inner → Run code W Q rest s') :
    Run code W Q (symc v j ++ rest) s := by
  have f := fits G.log hj
  obtain ⟨L1, L2⟩ := G.v.log
  obtain ⟨h1, h2, h3, h4, h5, m0, m1, m2, m4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have pk : cont N o c / 2 ^ (64 - T.L) = Huff.peek N (pos T N p (k + j)) T.L := by rw [← h11]; exact cont_peek (by omega)
  have pl : Huff.peek N (pos T N p (k + j)) T.L < 2 ^ T.L := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have e := G.tab _ pl
  obtain ⟨b1, b2, b3⟩ := G.v.bits _ pl
  have sy : sym T N p (k + j) = T.entry (Huff.peek N (pos T N p (k + j)) T.L) / 256 := rfl
  have ps : pos T N p (k + (j + 1)) = pos T N p (k + j) - T.entry (Huff.peek N (pos T N p (k + j)) T.L) % 256 := rfl
  generalize Huff.peek N (pos T N p (k + j)) T.L = x at *
  generalize T.entry x = y at *
  have hp : (64 - T.L) % 64 = 64 - T.L := by omega
  have hn : z.n ≤ 14 := by cases z <;> decide
  have sh : cont N o c * 2 ^ (y % 64) % W64 = cont N o (c + y % 256) := by rw [cont_shift]; congr 2; omega
  have u0 := G.hi .k2; have u1 := G.hi .k3; have u2 := G.l2; have u3 := G.l3; have w3 := G.w3
  have e' : le M2 (W.base .k2 + x * 2) 2 = y := by rw [Nat.mul_comm x 2]; exact e
  have jl : (j + 1) * T.L = j * T.L + T.L := Nat.succ_mul ..
  have fin : ∀ {m3' : Nat → Byte}, m3' = put s.m3 (W.base .k3 + k + j) 1 (byteOf (y / 256)) →
      (∀ i, i < k + (j + 1) → m3' (W.base .k3 + i) = BitVec.ofNat 8 (sym T N p i)) ∧
      ∀ i, k + (j + 1) ≤ i → m3' (W.base .k3 + i) = M3 (W.base .k3 + i) := by
    rintro _ rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> simp only [put]
    · by_cases q : i = k + j
      · subst q; rw [ite_eq_left (by omega), sy, show W.base .k3 + (k + j) - (W.base .k3 + k + j) = 0 by omega]
        simp only [byteOf, Nat.pow_zero, Nat.div_one]
      · rw [ite_eq_right (by omega)]; exact h14 i (by omega)
    · rw [ite_eq_right (by omega)]; exact h15 i (by omega)
  cases v <;> dsimp only [vw] at * <;> simp only [symc, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [h2, h3, h6, h8, m2, hp, pk, e', sh])
    obtain ⟨f1, f2⟩ := fin rfl
    exact go (c + y % 256) _ ⟨h1, by first | rfl | assumption, by first | rfl | assumption, h4, h5, m0, m1, by first | rfl | assumption, m4, by first | rfl | assumption, h7, rfl, by dsimp only [vw]; omega,
      by dsimp only [vw]; omega, by omega, by omega, h13, f1, f2⟩ rfl

/-- The symbols of a group from `j` on. -/
theorem group (v : V) (G : Fx W T z N n cap M2 M4) (room : k + z.n ≤ cap) {rest : List (Ln Lab)} {I : Nat}
    (go : ∀ c' s', At W T N n cap p M0 M1 M2 M3 M4 k z.n o c' (vw v s') s' → (vw v s').inner = I → Run code W Q rest s') :
    ∀ m j c s, j + m = z.n → At W T N n cap p M0 M1 M2 M3 M4 k j o c (vw v s) s → (vw v s).inner = I →
      Run code W Q ((List.range' j m).flatMap (symc v) ++ rest) s
  | 0, j, c, s, e, h, i => by cases (show j = z.n from e); exact go c s h i
  | m + 1, j, c, s, e, h, i => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    exact symbol v G (by omega) (by omega) h fun c' s' h' i' => group v G room go m (j + 1) c' s' (by omega) h' (i'.trans i)
end Zstd.Huff1
