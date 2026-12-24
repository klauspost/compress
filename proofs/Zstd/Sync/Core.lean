import Zstd.Copy.Bytes
import Zstd.Dec.Good
import Zstd.Sync.Entry
import Zstd.Sync.Contract
/-! `Pre` of `Sync/Contract.lean` as the regions of the proof's machine, a run there, and what that leaves as `Post`. -/
namespace Zstd.Sync
open Zstd.Asm Zstd.Copy
open Zstd.Seq (Seq State exec)
open Zstd.Dec (Src At tab_eq args_ok decoded_eq stream_eq)
open Zstd.Huff (V)
open VG (Mem Addr Region InRegions)

/-- The regions of `Given`. -/
@[reducible] def reg (g : Given) (k : Kind) : K → Region
  | .k0 => ⟨g.s, 264⟩ | .k1 => ⟨g.br, 41⟩ | .k2 => ⟨g.ctx, 232⟩ | .k3 => ⟨g.dt .ll, 4096⟩ | .k4 => ⟨g.dt .ml, 4096⟩ | .k5 => ⟨g.dt .off, 4096⟩
  | .k6 => ⟨g.inp, g.len⟩ | .k7 => ⟨g.out, g.room⟩ | .k8 => ⟨g.lit, g.llen + (slk k).n⟩ | .k9 => ⟨g.his, g.hlen⟩
@[reducible] def world (g : Given) (k : Kind) : World := .of (reg g k) [.k0, .k1, .k2, .k7] fun | 0 => g.s.toNat | 1 => g.br.toNat | _ => g.ctx.toNat
/-- Three arguments and a result, above the saved registers and the frame. On arm64, the values are above the room for other functions' arguments. -/
def lay : V → Lay | .arm64 => ⟨3, 8, 120, 10, 24, none⟩ | _ => ⟨3, 8, 112, 12, 0, none⟩

variable {g : Given} {P : Addr} {mem : Mem} {v : V} {k : Kind}
theorem Pre.fixed (h : Pre g v k P mem) (sp : (lay v).sp ≤ P.toNat) : Fixed (world g k) (lay v) P.toNat (g.rd k P) (g.wr v P) :=
  fixed_of (rk := [.k3, .k4, .k5, .k6, .k8, .k9]) h.places (by cases v <;> rfl) (by cases v <;> rfl) (fun k => by cases k <;> simp) (by decide) (by cases v <;> decide) sp

/-- What a run leaves in the proof's machine. -/
def Done (g : Given) (k : Kind) (mem : Mem) (u : St) : Prop :=
  Res (world g k) (fun _ => flat mem) (slk k) g.hlen g.pos (num mem g.ctx 200) (num mem g.s 256) (g.stream mem) (bytes mem g.lit g.llen) (g.decoded mem g.llen) g.pos
    (bytes mem g.lit g.llen) (bytes mem g.his g.hlen ++ bytes mem g.out g.pos) u
/-- **What the architectures' theorems come from.** -/
theorem Pre.run (h : Pre g v k P mem) (sp : (lay v).sp ≤ P.toNat) :
    (∀ i, i < (lay v).args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g k).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code v k) (world g k) (Done g k mem) (code v k .entry) s := by
  have X := h.fixed sp
  have a3 : (lay v).args = 3 := by cases v <;> rfl
  have lp : P.toNat + 24 < 281474976710656 := by have := X.top; rw [a3] at this; omega
  have hG := h.src
  have h7 : g.out.toNat + g.room < 281474976710656 := X.hi .k7
  have h8 : g.lit.toNat + (g.llen + (slk k).n) < 281474976710656 := X.hi .k8
  have h9 : g.his.toNat + g.hlen < 281474976710656 := X.hi .k9
  have h6 : g.pos ≤ g.room := h.pos
  refine ⟨by rw [a3]; exact args_ok h.args lp rfl rfl rfl, fun s hs => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, num mem g.ctx 96 = n := ⟨_, rfl⟩
  have cn : g.cnt = n + 1 := by rw [← hn]; exact hG.cnt.symm
  have A : At g.toSrc (world g k) := fun p => by cases p <;> rfl
  obtain ⟨lim, ks, ws⟩ := hG.ks A
  obtain ⟨-, d2, d3, d4⟩ := hG.reader
  obtain ⟨i0, i1, i2⟩ := h.ptrs
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := h.nums
  have n63 : n < 9223372036854775808 := by rw [← hn]; exact n5
  refine entry_ok (M := fun _ => flat mem) (H := g.hlen) (T0 := g.pos) (win := num mem g.ctx 200) (S0 := num mem g.s 256) (n := n) (L := g.llen) (w := g.w mem) (x := (g.start mem 0).r)
    (c := g.cursor mem) (r := g.bitsRead mem) (sz := g.size) (lim := lim) (l0 := bytes mem g.lit g.llen) (o := bytes mem g.his g.hlen ++ bytes mem g.out g.pos)
    ⟨rfl, rfl, rfl, fun p => by cases p <;> rfl, rfl, rfl, rfl, rfl, rfl, X.hi, rfl, rfl, rfl⟩
    ⟨(num_eq ..).symm.trans n2, read_at i1, (num_eq ..).symm⟩ ks rfl n4 ?_ n63 (hG.prev_ok 0) ⟨(hG.prev 144 (by simp)).2, (hG.prev 152 (by simp)).2, (hG.prev 160 (by simp)).2⟩
    (bytes_len ..) (Nat.le_of_eq (Nat.add_assoc ..)) (fun j hj => bytes_get hj (by omega)) ws d3 d4 (Or.symm d2) (is_view h9 (Nat.lt_of_le_of_lt (Nat.add_le_add_left h6 _) h7))
    (by rw [List.length_append, bytes_len, bytes_len]) h6 (congrFun hs) fun u f => ?_
  · refine ⟨read_of hG.inp, hG.val, (num_eq ..).symm, (at8 mem g.br 40).symm, hG.tab0, read_at (hG.tabs .ml), read_at (hG.tabs .off), (num_eq ..).symm, (num_eq ..).symm, (num_eq ..).symm,
      (num_eq ..).symm.trans hn, (num_eq ..).symm.trans n0, read_at i0, (num_eq ..).symm.trans n1, (num_eq ..).symm.trans n2, read_at i1, read_at i2, (num_eq ..).symm.trans n3, (num_eq ..).symm,
      (num_eq ..).symm, (num_eq ..).symm, (num_eq ..).symm, fun _ _ => rfl⟩
  · unfold left at f
    rw [← cn, tab_eq A] at f
    show Res _ _ _ _ _ _ _ _ _ (g.decoded mem g.llen) _ _ _ u
    rw [decoded_eq, stream_eq]; exact f

theorem Pre.post (h : Pre g v k P mem) (sp : (lay v).sp ≤ P.toNat) {mem' : Mem} {u : St} (f : Done g k mem u)
    {sl : Nat → Nat} (r : MRel (world g k) (lay v) P.toNat mem mem' u.mem u.rt sl) : Post g v k P mem mem' := by
  have X := h.fixed sp
  have h0 : g.s.toNat + 264 < 281474976710656 := X.hi .k0
  have h1 : g.br.toNat + 41 < 281474976710656 := X.hi .k1
  have h2 : g.ctx.toNat + 232 < 281474976710656 := X.hi .k2
  have h7 : g.out.toNat + g.room < 281474976710656 := X.hi .k7
  have h9 : g.his.toNat + g.hlen < 281474976710656 := X.hi .k9
  have a3 : 8 * (lay v).args = 24 ∧ (lay v).res = 8 := by cases v <;> exact ⟨rfl, rfl⟩
  have lp : P.toNat + 32 < 281474976710656 := by have := X.top; omega
  have h6 := h.pos
  have fl : ∀ (mem : Mem) (a : Addr), flat mem a.toNat = mem a := fun _ a => by simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨F, f⟩ := f
  have w : ∀ {j} {a : Addr}, a.toNat = (world g k).base j → ∀ d, d + 8 ≤ (world g k).len j → num mem' a d = le (u.mem j) ((world g k).base j + d) 8 := fun e d hd => by
    simp only [num, Mem.readW, BitVec.setWidth_eq]; exact r.at X _ e hd (by decide)
  have w0 := fun d hd => w (j := .k0) (a := g.s) rfl d (Nat.le_of_ble_eq_true hd)
  have w1 := fun d hd => w (j := .k1) (a := g.br) rfl d (Nat.le_of_ble_eq_true hd)
  have w2 := fun d hd => w (j := .k2) (a := g.ctx) rfl d (Nat.le_of_ble_eq_true hd)
  have ret : num mem' P 24 = u.rt := by
    have := r.rt
    rw [a3.1, a3.2, show BitVec.ofNat 64 (P.toNat + 24) = P + BitVec.ofNat 64 24 by bv_omega] at this
    simp only [num, Mem.readW, BitVec.setWidth_eq]; exact this
  have bits : g.bitsRead mem' = le (u.mem .k1) (g.br.toNat + 40) 1 := by
    have := r.at X .k1 (a := g.br) rfl (d := 40) (w := 1) (Nat.le_of_ble_eq_true rfl) (by decide)
    refine Eq.trans ?_ this
    rw [at_read, ← at8]; rfl
  have err : Err u → num mem' P 24 ∈ [1, 3, 4, 5, 6] := fun e => by rw [ret]; simpa only [Err, List.mem_cons, List.not_mem_nil, or_false] using e
  refine ⟨?_, fun a ha => ?_⟩
  · unfold Given.result
    cases q : g.decoded mem g.llen with
    | none =>
      rw [q] at f
      refine f.imp err fun ⟨e, i, j⟩ => ⟨ret.trans e, (w1 32 rfl).trans i, by rw [bits]; exact j⟩
    | some d =>
      rw [q] at f
      obtain ⟨l, x⟩ := d
      simp only [Option.bind_eq_bind, Option.bind_some]
      dsimp only at f ⊢
      revert f
      cases exec (num mem g.ctx 200) l (bytes mem g.lit g.llen) (bytes mem g.his g.hlen ++ bytes mem g.out g.pos) with
      | none => exact fun f => .inl (err f)
      | some e =>
        obtain ⟨l', o⟩ := e
        simp only [Option.bind_some]
        dsimp only [Dec.total]
        intro f
        by_cases rm : g.pos + (l.map fun e => e.ll + e.ml).sum + (slk k).n ≤ g.room
        · replace f := Eq.mp (ite_eq_left rm) f
          rw [ite_eq_left rm]
          obtain ⟨c, b, p, F, b64, xp, e1, e2, e3⟩ := f
          have cu : g.cursor mem' = c := (w1 32 rfl).trans F.cur
          have bi : g.bitsRead mem' = b := bits.trans F.bits
          have oT : num mem' g.ctx 136 = g.pos + (l.map fun e => e.ll + e.ml).sum := (w2 136 rfl).trans F.T
          refine ⟨ret.trans F.rt, ⟨⟨by rw [bi]; exact b64, by rw [cu, bi]; exact xp.symm⟩, ?_, ?_, ?_, ?_⟩, oT, ?_, ⟨?_, ?_⟩, ?_⟩
          · rw [cu]; exact (w1 24 rfl).trans F.val
          · exact (w0 144 rfl).trans F.p1
          · exact (w0 152 rfl).trans F.p2
          · exact (w0 160 rfl).trans F.p3
          · rw [oT]
            refine is_eq e3 e2 (fun j hj => ?_) fun j hj => ?_
            · simp only [view]; rw [ite_eq_left hj, ← fl mem]; congr 1; show g.his.toNat + j = _; bv_omega
            · have e : (g.out + BitVec.ofNat 64 j).toNat = g.out.toNat + j := by bv_omega
              rw [view_at, ← r.bytes .k7 (g.out + BitVec.ofNat 64 j) (by rw [e]; exact Nat.le_add_right ..) (by rw [e]; show _ < g.out.toNat + g.room; omega), e]
          · rw [e1]; exact congrArg (List.drop · _) ((w2 168 rfl).trans F.P).symm
          · exact (w2 104 rfl).trans F.L
          · refine ((w0 256 rfl).trans F.S).trans ?_
            rw [Nat.add_sub_cancel_left]
        · replace f := Eq.mp (ite_eq_right rm) f
          rw [ite_eq_right rm]; exact ret.trans f
  · have n1 := out_of ha (b := g.s + 144) (n := 24) (by simp) (by bv_omega)
    have n2 := out_of ha (b := g.s + 256) (n := 8) (by simp) (by bv_omega)
    have n3 := out_of ha (b := g.br + 24) (n := 17) (by simp) (by bv_omega)
    have n4 := out_of ha (b := g.ctx + 104) (n := 8) (by simp) (by bv_omega)
    have n5 := out_of ha (b := g.ctx + 136) (n := 8) (by simp) (by bv_omega)
    have n6 := out_of ha (b := g.ctx + 168) (n := 8) (by simp) (by bv_omega)
    have n7 := out_of ha (b := g.ctx + 208) (n := 24) (by simp) (by bv_omega)
    have n8 := out_of ha (b := g.out + BitVec.ofNat 64 g.pos) (n := g.room - g.pos) (by simp) (by bv_omega)
    have n9 := out_of ha (b := P + 24) (n := 8) (by simp) (by bv_omega)
    rw [show (g.s + 144).toNat = g.s.toNat + 144 by bv_omega] at n1
    rw [show (g.s + 256).toNat = g.s.toNat + 256 by bv_omega] at n2
    rw [show (g.br + 24).toNat = g.br.toNat + 24 by bv_omega] at n3
    rw [show (g.ctx + 104).toNat = g.ctx.toNat + 104 by bv_omega] at n4
    rw [show (g.ctx + 136).toNat = g.ctx.toNat + 136 by bv_omega] at n5
    rw [show (g.ctx + 168).toNat = g.ctx.toNat + 168 by bv_omega] at n6
    rw [show (g.ctx + 208).toNat = g.ctx.toNat + 208 by bv_omega] at n7
    rw [show (g.out + BitVec.ofNat 64 g.pos).toNat = g.out.toNat + g.pos by bv_omega] at n8
    rw [show (P + 24).toNat = P.toNat + 24 by bv_omega] at n9
    by_cases c0 : g.s.toNat ≤ a.toNat ∧ a.toNat < g.s.toNat + 264
    · rw [← r.bytes .k0 a c0.1 c0.2, ← fl mem a]; exact F.m0 _ (by show _ < g.s.toNat + 144 ∨ (g.s.toNat + 168 ≤ _ ∧ _ < g.s.toNat + 256) ∨ g.s.toNat + 264 ≤ _; omega)
    by_cases c1 : g.br.toNat ≤ a.toNat ∧ a.toNat < g.br.toNat + 41
    · rw [← r.bytes .k1 a c1.1 c1.2, ← fl mem a]; exact F.m1 _ (by show _ < g.br.toNat + 24 ∨ g.br.toNat + 41 ≤ _; omega)
    by_cases c2 : g.ctx.toNat ≤ a.toNat ∧ a.toNat < g.ctx.toNat + 232
    · rw [← r.bytes .k2 a c2.1 c2.2, ← fl mem a]
      exact F.m2 _ (by show _ < g.ctx.toNat + 104 ∨ (g.ctx.toNat + 112 ≤ _ ∧ _ < g.ctx.toNat + 136) ∨ (g.ctx.toNat + 144 ≤ _ ∧ _ < g.ctx.toNat + 168) ∨
        (g.ctx.toNat + 176 ≤ _ ∧ _ < g.ctx.toNat + 208) ∨ g.ctx.toNat + 232 ≤ _; omega)
    by_cases c7 : g.out.toNat ≤ a.toNat ∧ a.toNat < g.out.toNat + g.room
    · rw [← r.bytes .k7 a c7.1 c7.2, ← fl mem a]
      have := F.old (a.toNat - g.out.toNat) (by omega)
      rwa [show (world g k).base .k7 = g.out.toNat from rfl, show g.out.toNat + (a.toNat - g.out.toNat) = a.toNat by omega] at this
    refine r.same a (fun j w => ?_) (by rw [a3.2]; omega) (not_frame X ha fun r h => by
      simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by cases v <;> exact h))))))))))
    cases j <;> first | exact c0 | exact c1 | exact c2 | exact c7 | exact absurd w Bool.false_ne_true
end Zstd.Sync
