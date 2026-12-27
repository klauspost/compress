import Zstd.Call
import Zstd.Dec.Entry
import Zstd.Dec.Contract
import Zstd.Dec.Good
/-! `Pre` of `Dec/Contract.lean` as the regions of the proof's machine, a run there, and what that leaves as `Post`. -/
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)
open VG (Mem Addr Region InRegions)

/-- The regions of `Given`. -/
@[reducible] def reg (g : Given) : K → Region
  | .k0 => ⟨g.s, 264⟩ | .k1 => ⟨g.br, 41⟩ | .k2 => ⟨g.ctx, 136⟩ | .k3 => ⟨g.dt .ll, 4096⟩ | .k4 => ⟨g.dt .ml, 4096⟩ | .k5 => ⟨g.dt .off, 4096⟩
  | .k6 => ⟨g.seqs, 24 * g.cnt⟩ | .k7 => ⟨g.inp, g.len⟩ | _ => ⟨0, 0⟩
@[reducible] def world (g : Given) : World := .of (reg g) [.k0, .k1, .k2, .k6] fun | 0 => g.s.toNat | 1 => g.br.toNat | _ => g.ctx.toNat
/-- Three arguments and a result, above the saved registers and the frame. -/
def lay (v : V) : Lay := ⟨3, 8, (frame v).1, (frame v).2, 0, none⟩

variable {g : Given} {P : Addr} {mem : Mem} {v : V} {z : Fills}
theorem Pre.fixed (h : Pre g v z P mem) (sp : (lay v).sp ≤ P.toNat) : Fixed (world g) (lay v) P.toNat (g.rd P) (g.wr v P) :=
  fixed_of (rk := [.k3, .k4, .k5, .k7]) h.places rfl (by cases v <;> rfl) (fun k => by cases k <;> simp) (by decide) (by cases v <;> decide) sp

/-- What a run leaves in the proof's machine. -/
def Done (g : Given) (mem : Mem) (u : St) : Prop :=
  Res (world g) (fun _ => flat mem) (g.stream mem) g.cnt g.seqs.toNat (num mem g.s 256) (flat mem) (g.result mem) u
/-- **What the architectures' theorems come from.** -/
theorem Pre.run (h : Pre g v z P mem) (sp : (lay v).sp ≤ P.toNat) :
    (∀ i, i < (lay v).args → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = (world g).arg i) ∧
    ∀ s : St, s.mem = (fun _ => flat mem) → Run (code v z) (world g) (Done g mem) (code v z .entry) s := by
  have X := h.fixed sp
  have lp : P.toNat + 24 < 281474976710656 := by have := X.top; simp only [lay] at this; omega
  have hG := h.src
  refine ⟨args_ok h.args lp rfl rfl rfl, fun s hs => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, num mem g.ctx 96 = n := ⟨_, rfl⟩
  have cn : g.cnt = n + 1 := by rw [← hn]; exact hG.cnt.symm
  have A : At g.toSrc (world g) := fun p => by cases p <;> rfl
  obtain ⟨lim, ks, ws⟩ := hG.ks A
  obtain ⟨-, d2, d3, d4⟩ := hG.reader
  refine entry_ok (M := fun _ => flat mem) (cnt := n) (S := num mem g.s 256) (L := num mem g.ctx 128) (w := g.w mem) (x := (g.start mem 0).r) (c := g.cursor mem) (r := g.bitsRead mem)
    (sz := g.size) (lim := lim)
    ⟨rfl, rfl, rfl, fun p => by cases p <;> rfl, by show 24 * g.cnt = _; rw [cn], rfl, rfl, rfl, rfl, X.hi, rfl, rfl, rfl⟩
    ks rfl ?_ (hG.prev_ok 0) h.lits ws d3 d4 (Or.symm d2) (congrFun hs) fun u f => ?_
  · refine ⟨read_of hG.inp, hG.val, (num_eq ..).symm, ?_, hG.tab0, read_at (hG.tabs .ml), read_at (hG.tabs .off),
      (num_eq ..).symm, (num_eq ..).symm, (num_eq ..).symm, (num_eq ..).symm.trans hn, read_at h.seqs, (num_eq ..).symm, (num_eq ..).symm, (num_eq ..).symm, (num_eq ..).symm, (num_eq ..).symm⟩
    exact (at8 mem g.br 40).symm
  · rw [← cn, tab_eq A] at f
    show Res _ _ (g.stream mem) _ _ _ _ (g.result mem) u
    rw [Given.result, decoded_eq, stream_eq]; exact f

theorem all_len {T : Part → Nat → Cell} {N : Nat} : ∀ {n x l y}, all T N n x = some (l, y) → l.length = n
  | 0, x, l, y, h => by simp only [all, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | n + 1, x, l, y, h => by
    rw [all_succ] at h
    cases h1 : one T N (n == 0) x with
    | none => rw [h1] at h; cases h
    | some a =>
      rw [h1, Option.bind_some] at h
      cases h2 : all T N n a.2 with
      | none => rw [h2] at h; cases h
      | some b =>
        rw [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, all_len (y := b.2) h2]

theorem Pre.post (h : Pre g v z P mem) (sp : (lay v).sp ≤ P.toNat) {mem' : Mem} {u : St} (f : Done g mem u)
    {sl : Nat → Nat} (r : MRel (world g) (lay v) P.toNat mem mem' u.mem u.rt sl) : Post g v P mem mem' := by
  have X := h.fixed sp
  have h0 : g.s.toNat + 264 < 281474976710656 := X.hi .k0
  have h1 : g.br.toNat + 41 < 281474976710656 := X.hi .k1
  have h2 : g.ctx.toNat + 136 < 281474976710656 := X.hi .k2
  have h6 : g.seqs.toNat + 24 * g.cnt < 281474976710656 := X.hi .k6
  have lp : P.toNat + 32 < 281474976710656 := X.top
  obtain ⟨F, f⟩ := f
  have ret : num mem' P 24 = u.rt := r.res ⟨rfl, rfl⟩
  obtain ⟨cur, bits⟩ := Src.reader_of (g := g.toSrc) r X rfl rfl
  refine ⟨?_, fun a ha => ?_⟩
  · cases q : g.result mem with
    | none =>
      rw [q] at f; dsimp only at f
      rw [ret]
      rcases f with ⟨e, i⟩ | ⟨e, i, j⟩
      · exact .inl ⟨e, by rw [r.num X .k2 (a := g.ctx) rfl (d := 96) (Nat.le_of_ble_eq_true rfl)]; exact i⟩
      · exact .inr ⟨e, cur.trans i, by rw [bits]; exact j⟩
    | some y =>
      rw [q] at f
      obtain ⟨c, b, m, F, b64, xp, wr, _⟩ := f
      have len : y.1.length = g.cnt := by
        unfold Given.result Src.decoded at q
        by_cases q0 : 64 < g.bitsRead mem
        · rw [ite_eq_left q0] at q; cases q
        · rw [ite_eq_right q0] at q; exact all_len (y := y.2) q
      refine ⟨ret.trans F.rt, ?_, Src.left_of r X rfl rfl rfl rfl F.toBack b64 xp, (r.num X .k2 rfl (Nat.le_of_ble_eq_true rfl)).trans F.L,
        (r.num X .k0 rfl (Nat.le_of_ble_eq_true rfl)).trans F.S⟩
      · refine List.ext_getElem? fun i => ?_
        by_cases hi : i < g.cnt
        · have e : y.1[i]? = some y.1[i] := List.getElem?_eq_getElem (by omega)
          obtain ⟨e1, e2, e3⟩ := wr i _ e
          rw [e, List.getElem?_map, List.getElem?_range hi, Option.map_some]
          refine congrArg some ?_
          rw [← F.m6] at e1 e2 e3
          simp only [Given.seq]
          have w := fun d (hd : d + 8 ≤ 24 * g.cnt) => r.num X .k6 (a := g.seqs) rfl (d := d) hd
          rw [w (24 * i) (by omega), w (24 * i + 8) (by omega), w (24 * i + 16) (by omega)]
          exact (congr (congr (congrArg Zstd.Seq.Seq.mk e1) e2) e3).symm
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · have n1 := out_at ha (b := g.s) (d := 144) (n := 24) (by simp) (by omega)
    have n2 := out_at ha (b := g.s) (d := 256) (n := 8) (by simp) (by omega)
    have n3 := out_at ha (b := g.br) (d := 24) (n := 17) (by simp) (by omega)
    have n4 := out_at ha (b := g.ctx) (d := 96) (n := 8) (by simp) (by omega)
    have n5 := out_at ha (b := g.ctx) (d := 128) (n := 8) (by simp) (by omega)
    have n6 := out_of ha (b := g.seqs) (n := 24 * g.cnt) (by simp) h6
    have n7 := out_at ha (b := P) (d := 24) (n := 8) (by simp) (by omega)
    refine r.kept (fun j w l t => ?_) (by simp only [lay]; omega) (not_frame X ha fun r h => by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    cases j <;> first | exact absurd w Bool.false_ne_true | skip
    · exact F.m0 _ (by show _ < g.s.toNat + 144 ∨ (g.s.toNat + 168 ≤ _ ∧ _ < g.s.toNat + 256) ∨ g.s.toNat + 264 ≤ _; omega)
    · exact F.m1 _ (by show _ < g.br.toNat + 24 ∨ g.br.toNat + 41 ≤ _; omega)
    · exact F.m2 _ (by show _ < g.ctx.toNat + 96 ∨ (g.ctx.toNat + 104 ≤ _ ∧ _ < g.ctx.toNat + 128) ∨ g.ctx.toNat + 136 ≤ _; omega)
    · exact absurd ⟨l, t⟩ n6
end Zstd.Dec
