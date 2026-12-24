import Zstd.Copy.Bytes
import Zstd.Exe.Entry
import Zstd.Exe.Contract
/-! `Pre` of `Exe/Contract.lean` as the regions of the proof's machine, a run there, and what that leaves as `Post`. -/
namespace Zstd.Exe
open Zstd.Asm Zstd.Copy
open Zstd.Seq (Seq exec)
open VG (Mem Addr Region InRegions)

/-- The regions of `Given`. -/
@[reducible] def reg (g : Given) (z : Slack) : K → Region
  | .k0 => ⟨g.ctx, 136⟩ | .k1 => ⟨g.seqs, 24 * g.cnt⟩ | .k2 => ⟨g.out, g.room⟩ | .k3 => ⟨g.his, g.hlen⟩ | .k4 => ⟨g.lit, g.llen + z.n⟩ | _ => ⟨0, 0⟩
@[reducible] def world (g : Given) (z : Slack) : World := .of (reg g z) [.k0, .k2] fun _ => g.ctx.toNat
/-- An argument and a result of one byte, above the saved registers and the frame. -/
def lay (v : Arch) : Lay := ⟨1, 1, (frame v).1, (frame v).2, 0, none⟩

variable {g : Given} {P : Addr} {mem : Mem} {v : Arch} {z : Slack}
theorem Pre.fixed (h : Pre g v z P mem) (sp : (lay v).sp ≤ P.toNat) : Fixed (world g z) (lay v) P.toNat (g.rd z P) (g.wr v P) :=
  fixed_of (rk := [.k1, .k3, .k4]) h.places rfl (by cases v <;> rfl) (fun k => by cases k <;> simp) (by decide) (by cases v <;> decide) sp

theorem all_eq : g.all mem = sqs (world g z) (fun _ => flat mem) 0 g.cnt := by
  simp only [Given.all, sqs, List.range_eq_range']
  exact List.map_congr_left fun i _ => by simp only [Given.seq, sq, num_eq, Nat.add_assoc]

/-- What a run leaves in the proof's machine. -/
def Done (g : Given) (z : Slack) (mem : Mem) (u : St) : Prop :=
  Res (world g z) (fun _ => flat mem) g.cnt g.hlen g.pos (bytes mem g.lit g.llen) (g.result mem) u
/-- **What the architectures' theorems come from.** -/
theorem Pre.run (h : Pre g v z P mem) (sp : (lay v).sp ≤ P.toNat) :
    (∀ i, i < (lay v).args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g z).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code v z) (world g z) (Done g z mem) (code v z .entry) s := by
  have X := h.fixed sp
  have h1 : g.seqs.toNat + 24 * g.cnt < 281474976710656 := X.hi .k1
  have h2 : g.out.toNat + g.room < 281474976710656 := X.hi .k2
  have h3 : g.his.toNat + g.hlen < 281474976710656 := X.hi .k3
  have h4 : g.lit.toNat + (g.llen + z.n) < 281474976710656 := X.hi .k4
  obtain ⟨i0, i1, i2, i3⟩ := h.ptrs
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := h.nums
  refine ⟨fun i hi => ?_, fun s hs => ?_⟩
  · obtain rfl : i = 0 := by simp only [lay] at hi; omega
    rw [show BitVec.ofNat 64 (P.toNat + 8 * 0) = P by bv_omega, flat_read]; exact read_of h.arg
  · have hq := h.seqs; have hl := h.lits; have hr := h.room
    rw [all_eq (z := z)] at hq hl hr
    refine entry_ok (M := fun _ => flat mem) (cnt := g.cnt) (H := g.hlen) (win := num mem g.ctx 120) (T := g.pos) (l0 := bytes mem g.lit g.llen)
      (o := bytes mem g.his g.hlen ++ bytes mem g.out g.pos) ⟨rfl, rfl, rfl, rfl, rfl, X.hi, rfl⟩ n5
      ⟨read_of i0, (num_eq ..).symm.trans n0, (num_eq ..).symm.trans n2, read_at i1, read_at i2, (num_eq ..).symm.trans n1, read_at i3, (num_eq ..).symm.trans n3, (num_eq ..).symm.trans n4, (num_eq ..).symm⟩
      (by omega) ⟨fun j _ hj => hq _ (List.mem_map_of_mem (List.mem_range'_1.mpr ⟨by omega, by omega⟩)), by rw [bytes_len]; exact hl, Nat.le_refl _, by rw [bytes_len]; exact Nat.le_of_eq (Nat.add_assoc ..),
        hr, fun j hj => by rw [bytes_len] at hj; exact bytes_get hj (by omega)⟩ (is_view h3 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show g.pos ≤ g.room by have := h.room; omega) _) h2)) (by rw [List.length_append, bytes_len, bytes_len]) (congrFun hs) fun u f => ?_
    show Res _ _ _ _ _ _ (g.result mem) u
    unfold Given.result; rw [all_eq (z := z)]; exact f

theorem Pre.post (h : Pre g v z P mem) (sp : (lay v).sp ≤ P.toNat) {mem' : Mem} {u : St} (f : Done g z mem u)
    {sl : Nat → Nat} (r : MRel (world g z) (lay v) P.toNat mem mem' u.mem u.rt sl) : Post g v P mem mem' := by
  have X := h.fixed sp
  have h0 : g.ctx.toNat + 136 < 281474976710656 := X.hi .k0
  have h2 : g.out.toNat + g.room < 281474976710656 := X.hi .k2
  have h3 : g.his.toNat + g.hlen < 281474976710656 := X.hi .k3
  have lp : P.toNat + 9 < 281474976710656 := X.top
  have hr := h.room
  obtain ⟨f0, f1, f2⟩ := f
  have fl : ∀ (mem : Mem) (a : Addr), flat mem a.toNat = mem a := fun _ a => by simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have w : ∀ d, d + 8 ≤ 136 → num mem' g.ctx d = le (u.mem .k0) (g.ctx.toNat + d) 8 := fun d hd => by
    simp only [num, Mem.readW, BitVec.setWidth_eq]; exact r.at X .k0 rfl hd (by decide)
  have ret : ∀ n, n < 256 → u.rt = n → mem' (P + 8) = BitVec.ofNat 8 n := fun n hn e => by
    have := r.rt
    rw [show BitVec.ofNat 64 (P.toNat + 8 * (lay v).args) = P + 8 by simp only [lay]; bv_omega, show (lay v).res = 1 from rfl, flat_read, le_one, fl, e] at this
    apply BitVec.eq_of_toNat_eq; rw [this, BitVec.toNat_ofNat]; omega
  have old : ∀ a : Addr, ¬ InRegions (⟨g.ctx + 24, 8⟩ :: ⟨g.ctx + 104, 16⟩ :: ⟨g.out + BitVec.ofNat 64 g.pos, g.room - g.pos⟩ :: (stack (frame v) P ++ [⟨P + 8, 1⟩])) a 1 → mem' a = mem a := by
    intro a ha
    have n1 := out_of ha (b := g.ctx + 24) (n := 8) (by simp) (by bv_omega)
    have n2 := out_of ha (b := g.ctx + 104) (n := 16) (by simp) (by bv_omega)
    have n3 := out_of ha (b := g.out + BitVec.ofNat 64 g.pos) (n := g.room - g.pos) (by simp) (by bv_omega)
    have n4 := out_of ha (b := P + 8) (n := 1) (by simp) (by bv_omega)
    rw [show (g.ctx + 24).toNat = g.ctx.toNat + 24 by bv_omega] at n1
    rw [show (g.ctx + 104).toNat = g.ctx.toNat + 104 by bv_omega] at n2
    rw [show (g.out + BitVec.ofNat 64 g.pos).toNat = g.out.toNat + g.pos by bv_omega] at n3
    rw [show (P + 8).toNat = P.toNat + 8 by bv_omega] at n4
    by_cases c0 : g.ctx.toNat ≤ a.toNat ∧ a.toNat < g.ctx.toNat + 136
    · rw [← r.bytes .k0 a c0.1 c0.2, ← fl mem a]
      exact f0 _ (by show _ < g.ctx.toNat + 24 ∨ (g.ctx.toNat + 32 ≤ _ ∧ _ < g.ctx.toNat + 104) ∨ g.ctx.toNat + 120 ≤ _; omega)
    by_cases c2 : g.out.toNat ≤ a.toNat ∧ a.toNat < g.out.toNat + g.room
    · rw [← r.bytes .k2 a c2.1 c2.2, ← fl mem a]
      have := f1 (a.toNat - g.out.toNat) (by omega)
      rwa [show (world g z).base .k2 = g.out.toNat from rfl, show g.out.toNat + (a.toNat - g.out.toNat) = a.toNat by omega] at this
    refine r.same a (fun j w => ?_) (by simp only [lay]; omega) (not_frame X ha fun r h => by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inl h))))
    cases j <;> first | exact c0 | exact c2 | exact absurd w Bool.false_ne_true
  refine ⟨?_, old⟩
  cases q : g.result mem with
  | none =>
    rw [q] at f2
    exact ⟨ret 0 (by decide) f2.1, by rw [w 24 (by decide)]; exact f2.2⟩
  | some y =>
    rw [q] at f2
    obtain ⟨e1, e2, T, p, e3, e4, e5, e6, e7, e8⟩ := f2
    have e8 : T ≤ g.room := e8
    refine ⟨ret 1 (by decide) e1, (w 24 (by decide)).trans e2, ?_, by rw [w 112 (by decide), show le (u.mem .k0) (g.ctx.toNat + 112) 8 = p from e4]; exact e7⟩
    rw [w 104 (by decide), show le (u.mem .k0) (g.ctx.toNat + 104) 8 = T from e3]
    refine is_eq e6 e5 (fun j hj => ?_) fun j hj => ?_
    · simp only [view]; rw [ite_eq_left hj, ← fl mem]; congr 1; show g.his.toNat + j = _; bv_omega
    · have e : (g.out + BitVec.ofNat 64 j).toNat = g.out.toNat + j := by bv_omega
      rw [view_at, ← r.bytes .k2 (g.out + BitVec.ofNat 64 j) (by rw [e]; exact Nat.le_add_right ..) (by rw [e]; show _ < g.out.toNat + g.room; omega), e]
end Zstd.Exe
