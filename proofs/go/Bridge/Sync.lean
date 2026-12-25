import Bridge.Dec
import Bridge.SyncFacts
import Zstd.AMD64.Sync
import Zstd.ARM64.Sync
import Zstd.Sync.Test
/-! The contract that go2lean trusts for the functions `sequenceDecs_decodeSync_…` is what the assembly does, on both processors. Not proved: `AtS`, that `decodeSyncSimple` sets
the fields of the context as it should, and that Go's objects are apart. -/
open Go2Lean Bridge Zstd Zstd.Asm Zstd.Seq
open Zstd.Exe (by8)
open Zstd.Sync (Block Kind fls slk)
open VG (Mem Addr Region InRegions)
namespace decgo
/-- Where the assembly finds what Go gives it. -/
structure WhereS extends Source where
  (out lit his : Addr)
/-- The decoder `s`, with its reader and tables, its output and its literals, and the history are in memory. -/
structure HoldsS (w : WhereS) (m : Mem) (s : sequenceDecs) (hist : Slice UInt8) : Prop extends Reads w.toSource m s where
  out : bytes m w.out s.out.data.size = by8 (nb s.out)
  lit : bytes m w.lit s.literals.data.size = by8 (nb s.literals)
  his : bytes m w.his hist.data.size = by8 (nb hist)
/-- The function that Go calls. -/
def kindOf (useSafe lte56bits : Bool) : Kind := if useSafe then .safe else if lte56bits then .one else .two
/-- What the assembly's contract calls these. The output has `room` bytes in all. -/
def givenS (w : WhereS) (s : sequenceDecs) (hist : Slice UInt8) (room : Nat) : Sync.Given :=
  ⟨src w.toSource s s.nSeqs.toInt.toNat, w.out, w.lit, w.his, s.out.data.size, room, s.literals.data.size, hist.data.size⟩
/-- What `decodeSyncSimple` puts in the context for the assembly, whose arguments are at `P`, and that Go's objects are apart. The slack behind the literals is in their capacity. -/
structure AtS (v : Huff.V) (k : Kind) (P : Addr) (m : Mem) (w : WhereS) (s : sequenceDecs) (hist : Slice UInt8) (room : Nat) (win : Int64) : Prop
    extends Starts m w.toSource s s.nSeqs.toInt.toNat where
  args : m.readW P 64 = w.s ∧ m.readW (P + 8) 64 = w.br ∧ m.readW (P + 16) 64 = w.ctx
  ptrs : m.readW (w.ctx + 112) 64 = w.out ∧ m.readW (w.ctx + 144) 64 = w.lit ∧ m.readW (w.ctx + 176) 64 = w.his
  nums : num m w.ctx 104 = s.literals.data.size ∧ num m w.ctx 128 = room ∧ num m w.ctx 136 = s.out.data.size ∧ num m w.ctx 184 = hist.data.size ∧ num m w.ctx 200 = win.toInt.toNat
  places : Places ((givenS w s hist room).rd k P) ((givenS w s hist room).wr v P)

variable {v : Huff.V} {k : Kind} {P : Addr} {m m' : Mem} {w : WhereS} {s : sequenceDecs} {hist : Slice UInt8} {room : Nat} {win : Int64} {u one : Bool}
theorem pre_ofS (e : AtS v (kindOf u one) P m w s hist room win) (h : HoldsS w m s hist) (g : good s) (hz : one = true → few s) (hn : s.nSeqs.toInt < 1099511627776)
    (hr : s.out.data.size ≤ room) : Sync.Pre (givenS w s hist room) v (kindOf u one) P m := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := e.nums
  have wl := Int64.toInt_lt win
  have it := e.iteration
  refine ⟨e.args, good_eq e.toStarts h.toReads g fun h => hz ?_, e.ptrs, ⟨n1, n2, n3, n4, ?_, ?_⟩, hr, e.places⟩
  · cases u <;> cases one <;> first | rfl | cases h
  · rw [show num m (givenS w s hist room).ctx 200 = _ from n5]; omega
  · show num m w.ctx 96 < _; omega
theorem result_eqS (e : AtS v k P m w s hist room win) (h : HoldsS w m s hist) (g : good s) :
    (givenS w s hist room).result m = (⟨nb hist, nb s.out, nb s.literals, s.nSeqs.toInt.toNat, win.toInt.toNat⟩ : Block).result (inp s) := by
  unfold Sync.Given.result Block.result
  rw [show (givenS w s hist room).decoded m (givenS w s hist room).llen = _ from decoded_eq e.toStarts h.toReads g _, show num m (givenS w s hist room).ctx 200 = _ from e.nums.2.2.2.2,
    show bytes m (givenS w s hist room).lit (givenS w s hist room).llen = _ from h.lit, show bytes m (givenS w s hist room).his (givenS w s hist room).hlen = _ from h.his,
    show bytes m (givenS w s hist room).out (givenS w s hist room).pos = _ from h.out, nb_len]
  rfl

/-- What a decoder leaves in memory are values of the model. -/
theorem gives_ofS (e : AtS v (kindOf u one) P m w s hist room win) (h : HoldsS w m s hist) (g : good s) (h0 : s.seqSize = 0) (hn : s.nSeqs.toInt < 1099511627776)
    (hl : (s.literals.data.size : Int) < 1099511627776) (hr : s.out.data.size ≤ room) (p : Sync.Post (givenS w s hist room) v (kindOf u one) P m m') :
    ∃ (t : sequenceDecs) (out : Slice UInt8) (ret pos lpos lr : Int64), HoldsS w m' t hist ∧ bytes m' w.out out.data.size = by8 (nb out) ∧ out.data.size = room ∧ t.br.isSome ∧
      m'.readW (P + 24) 64 = ret.toBitVec ∧ m'.readW (w.ctx + 136) 64 = pos.toBitVec ∧ m'.readW (w.ctx + 168) 64 = lpos.toBitVec ∧ m'.readW (w.ctx + 104) 64 = lr.toBitVec ∧
      syncs s t hist out win u ret pos lpos lr := by
  have low := e.places.low
  have ol := low ⟨w.out, room⟩ (by simp [Sync.Given.wr, givenS])
  have keep := keep_of e.places p.same (by
    simp only [Sync.Given.wr, givenS, src, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append] at low ⊢
    obtain ⟨-, l1, l2, l3, -⟩ := low
    refine ⟨⟨_, .head _, fun a => ?_⟩, ⟨_, .head _, fun a => ?_⟩, ⟨_, .tail _ (.head _), fun a => ?_⟩, ⟨_, .tail _ (.tail _ (.head _)), fun a => ?_⟩, ⟨_, .tail _ (.tail _ (.head _)), fun a => ?_⟩,
      ⟨_, .tail _ (.tail _ (.head _)), fun a => ?_⟩, ⟨_, .tail _ (.tail _ (.head _)), fun a => ?_⟩, ⟨_, .tail _ (.tail _ (.tail _ (.head _))), fun a => ?_⟩,
      fun r hr => ⟨r, by simp [hr], fun a => id⟩, ⟨⟨P + 24, 8⟩, by simp, fun a => id⟩, fun r hr => absurd hr List.not_mem_nil⟩
    all_goals simp only [Region.Contains] at ol ⊢; bv_omega)
  -- The output that was there is too: it is written behind it.
  have ko : bytes m' w.out s.out.data.size = bytes m w.out s.out.data.size := by
    refine List.map_congr_left fun j hj => p.same _ ?_
    have hj := List.mem_range.1 hj
    have ho : (⟨w.out, room⟩ : Region).Contains (w.out + BitVec.ofNat 64 j) 1 := by simp only [Region.Contains] at ol ⊢; bv_omega
    have ap := e.places.apart.1
    simp only [Sync.Given.wr, givenS, src, List.cons_append, List.nil_append, List.pairwise_cons, List.forall_mem_cons, List.forall_mem_append] at low ap
    obtain ⟨-, l1, l2, l3, -⟩ := low
    obtain ⟨⟨-, -, a1, -⟩, ⟨-, a2, -⟩, ⟨a3, -⟩, a4, -⟩ := ap
    have b1 := fun x => a1 _ x ho; have b2 := fun x => a2 _ x ho; have b3 := fun x => a3 _ x ho
    rintro ⟨r', hr', c⟩
    simp only [givenS, src, List.mem_cons] at hr'
    simp only [Region.Contains] at b1 b2 b3 ol
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr'
    case inr.inr.inr.inr.inr.inr.inr.inr =>
      rcases List.mem_append.1 hr' with hr' | hr'
      · exact a4.1 r' hr' _ ho c
      · rw [List.mem_singleton.1 hr'] at c; exact a4.2.1 _ ho c
    all_goals simp only [Region.Contains] at c
    · exact b1 (by bv_omega)
    · exact b1 (by bv_omega)
    · exact b2 (by bv_omega)
    · exact b3 (by bv_omega)
    · exact b3 (by bv_omega)
    · exact b3 (by bv_omega)
    · exact b3 (by bv_omega)
    · bv_omega
  have rl : room < 2 ^ 63 := by simp only at ol; omega
  refine ⟨behind w.toSource m' s, slice m' w.out room rl, int m' (P + 24), int m' (w.ctx + 136), int m' (w.ctx + 168), int m' (w.ctx + 104),
    ⟨reads_behind h.toReads e.places keep (by simp [Sync.Given.rd, givenS, src]) (fun p => by cases p <;> simp [Sync.Given.rd, givenS, src]), ko.trans h.out,
      (bytes_keep e.places keep (b := w.lit) (n := s.literals.data.size + (slk (kindOf u one)).n) (by simp [Sync.Given.rd, givenS]) (Nat.le_add_right _ _)).trans h.lit,
      (bytes_keep e.places keep (b := w.his) (n := hist.data.size) (by simp [Sync.Given.rd, givenS]) (Nat.le_refl _)).trans h.his⟩,
    by rw [slice_size, slice_nb], slice_size, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have sk : (slk (kindOf u one)).n = if u = true then 0 else 32 := by cases u <;> cases one <;> rfl
  have r := p.result; rw [result_eqS e h g] at r
  unfold syncs
  refine ⟨?_, rfl⟩
  rw [slice_size]
  show Block.Gives _ (inp s) _ _ _
  unfold Block.Gives
  revert r
  cases c : (⟨nb hist, nb s.out, nb s.literals, s.nSeqs.toInt.toNat, win.toInt.toNat⟩ : Block).result (inp s) with
  | some a =>
    obtain ⟨⟨l, x⟩, l', o⟩ := a
    have sz := g.1.size_le (Sync.Block.decoded_of c)
    simp only [nb_len] at sz
    rw [sk]
    dsimp only
    rw [nb_len]
    generalize (if u = true then 0 else 32) = sl
    show (if s.out.data.size + Dec.made l + _ ≤ room then _ else _) → _
    split
    · rintro ⟨r0, d⟩
      have ⟨dv, dp⟩ := left_eq h.toReads d.left
      have pe : num m' w.ctx 136 = s.out.data.size + Dec.made l := d.pos
      have pi := int_num pe (by omega)
      have ll := s.literals.size_lt
      have li := int_num (m := m') (a := w.ctx) (k := 168) rfl (Nat.lt_of_le_of_lt d.lits.2.1 (by show s.literals.data.size < _; omega))
      refine ⟨int_num r0 (by decide), ⟨d.left.bit.1, d.left.bit.2⟩, dv, dp, pi, ?_, ?_, ?_, int_num d.lits.2.2 (by omega), size_eq h.toReads h0 (by omega) d.size⟩
      · refine d.out.trans ?_
        rw [show bytes m (givenS w s hist room).his (givenS w s hist room).hlen = _ from h.his]
        refine congrArg _ ?_
        show bytes m' w.out (num m' w.ctx 136) = by8 ((nb (slice m' w.out room rl)).take (int m' (w.ctx + BitVec.ofNat 64 136)).toInt.toNat)
        rw [pi, Int.toNat_natCast, pe, bytes_take (n := room) (by omega), ← slice_nb (h := rl)]; simp only [by8, List.map_take]
      · rw [show (int m' (w.ctx + 168)).toInt = _ from li]
        exact ⟨Int.natCast_nonneg _, by have := d.lits.2.1; rw [nb_len]; exact Int.ofNat_le.2 this⟩
      · rw [show (int m' (w.ctx + 168)).toInt = _ from li, Int.toNat_natCast]
        refine d.lits.1.trans ?_
        rw [show bytes m (givenS w s hist room).lit (givenS w s hist room).llen = _ from h.lit]; simp only [by8, List.map_drop]; rfl
    · exact fun r => int_num r (by decide)
  | none =>
    rintro (r | ⟨r, c0, u⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at r
      have e1 := int_num (m := m') (a := P) (k := 24) rfl (by omega)
      left
      show (int m' (P + BitVec.ofNat 64 24)).toInt = 1 ∨ (int m' (P + BitVec.ofNat 64 24)).toInt = 3 ∨ (int m' (P + BitVec.ofNat 64 24)).toInt = 4 ∨ (int m' (P + BitVec.ofNat 64 24)).toInt = 5 ∨
        (int m' (P + BitVec.ofNat 64 24)).toInt = 6
      rw [e1]; omega
    · exact .inr ⟨int_num r (by decide), c0, u⟩

/-- amd64, with BMI2 and without; and the functions that fill the reader once or twice for a sequence, and the one that copies no byte too many. -/
theorem decodeSync_amd64 (bmi2 : Bool) (u one : Bool) {v : VG.X86_64.State} (e : AtS (AMD64.kind bmi2) (kindOf u one) P v.mem w s hist room win) (h : HoldsS w v.mem s hist) (g : good s) (h0 : s.seqSize = 0) (hz : one = true → few s)
    (hn : s.nSeqs.toInt < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776) (hr : s.out.data.size ≤ room)
    (rd : v.rd = (givenS w s hist room).rd (kindOf u one) P) (wr : v.wr = (givenS w s hist room).wr (AMD64.kind bmi2) P) (sp : (v.gpr .rsp).toNat + 112 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval (AMD64.syn bmi2 (kindOf u one)) (fun x => (∃ (t : sequenceDecs) (out : Slice UInt8) (ret pos lpos lr : Int64), HoldsS w x.mem t hist ∧ bytes x.mem w.out out.data.size = by8 (nb out) ∧
      out.data.size = room ∧ t.br.isSome ∧ x.mem.readW (P + 24) 64 = ret.toBitVec ∧ x.mem.readW (w.ctx + 136) 64 = pos.toBitVec ∧ x.mem.readW (w.ctx + 168) 64 = lpos.toBitVec ∧
      x.mem.readW (w.ctx + 104) 64 = lr.toBitVec ∧ syncs s t hist out win u ret pos lpos lr) ∧ x.gpr .rsp = v.gpr .rsp) (AMD64.syn bmi2 (kindOf u one) .entry) v :=
  (AMD64.decodeSync_vg bmi2 (kindOf u one) (pre_ofS e h g hz hn hr) rd wr sp).mono fun _ r => ⟨gives_ofS e h g h0 hn hl hr r.1, r.2⟩
/-- arm64 -/
theorem decodeSync_arm64 (u one : Bool) {v : VG.AArch64.State} (e : AtS .arm64 (kindOf u one) P v.mem w s hist room win) (h : HoldsS w v.mem s hist) (g : good s) (h0 : s.seqSize = 0) (hz : one = true → few s)
    (hn : s.nSeqs.toInt < 1099511627776) (hl : (s.literals.data.size : Int) < 1099511627776) (hr : s.out.data.size ≤ room)
    (rd : v.rd = (givenS w s hist room).rd (kindOf u one) P) (wr : v.wr = (givenS w s hist room).wr .arm64 P) (sp : v.sp.toNat + 120 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval (ARM64.syn (kindOf u one)) (fun x => (∃ (t : sequenceDecs) (out : Slice UInt8) (ret pos lpos lr : Int64), HoldsS w x.mem t hist ∧ bytes x.mem w.out out.data.size = by8 (nb out) ∧
      out.data.size = room ∧ t.br.isSome ∧ x.mem.readW (P + 24) 64 = ret.toBitVec ∧ x.mem.readW (w.ctx + 136) 64 = pos.toBitVec ∧ x.mem.readW (w.ctx + 168) 64 = lpos.toBitVec ∧
      x.mem.readW (w.ctx + 104) 64 = lr.toBitVec ∧ syncs s t hist out win u ret pos lpos lr) ∧ ARM64.Kept v x) (ARM64.syn (kindOf u one) .entry) v :=
  (ARM64.decodeSync_vg (kindOf u one) (pre_ofS e h g hz hn hr) rd wr sp).mono fun _ r => ⟨gives_ofS e h g h0 hn hl hr r.1, r.2⟩
end decgo

/-! `AtS`, `HoldsS`, `good` and `few` can all be true, with the memory of `proofs/Zstd/Sync/Test.lean`: one sequence, tables of one cell, and a literal. -/
section
open decgo
def exWhereS : WhereS := ⟨⟨0x10000, 0x2000, 0x3000, 0x5000, fun | .ll => 0x20000 | .ml => 0x21000 | .off => 0x22000⟩, 0x6000, 0x7000, 0x8000⟩
def exFirstS : Part → decSymbol | .ll => 0x100000000 | .ml => 0x500000000 | .off => 0x100000100
def exPartS (p : Part) : sequenceDec :=
  { (default : sequenceDec) with fse := some { (default : fseDecoder) with dt := ⟨exTable (exFirstS p) 511, by rw [ex_size]; decide⟩, maxBits := 1 }, state := { (default : fseState) with state := exFirstS p } }
def exOne (n : UInt8) : Slice UInt8 := ⟨#[n], by simp⟩
def exDecsS : sequenceDecs := { (default : sequenceDecs) with
  litLengths := exPartS .ll, matchLengths := exPartS .ml, offsets := exPartS .off, maxBits := 3
  prevOffset := ⟨#[1, 4, 3], by simp⟩, literals := exOne 9, out := exOne 8, nSeqs := 1
  br := some { «in» := ⟨#[3], by simp⟩, value := 3, cursor := 0, bitsRead := 62 } }
attribute [local irreducible] exTable
theorem ex_tabS (p : Part) : (inp exDecsS).tab p = (exTable (exFirstS p) 511).toList.map (·.toNat) := by cases p <;> rfl
example (v : Huff.V) (u one : Bool) : AtS v (kindOf u one) 0x1000 Sync.sampleMem exWhereS exDecsS (exOne 7) 39 1024 where
  args := by decide +kernel
  inn := by decide +kernel
  tabs p := by cases p <;> decide +kernel
  states p := by cases p <;> decide +kernel
  iteration := by decide +kernel
  ptrs := by decide +kernel
  nums := by decide +kernel
  places := by cases v <;> cases u <;> cases one <;> exact Fse.places_of (by decide +kernel)
example : HoldsS exWhereS Sync.sampleMem exDecsS (exOne 7) where
  inn := by decide +kernel
  value := by decide +kernel
  cursor := by decide +kernel
  bitsRead := by decide +kernel
  tab p i hi := by
    have a : ∀ j, j < 8 → ∀ k, k < 64 → num Sync.sampleMem (exWhereS.dt p) (8 * (64 * j + k)) = if 64 * j + k = 0 then (exFirstS p).toNat else 0 := by cases p <;> decide +kernel
    have := a (i / 64) (by omega) (i % 64) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this
    rw [this, word, ex_tabS, ex_word hi]
  prev := by decide +kernel
  seqSize := by decide +kernel
  out := by decide +kernel
  lit := by decide +kernel
  his := by decide +kernel
theorem ex_cellS {p c} (h : (inp exDecsS).has p c) : c = Sync.sampleCell p := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · cases p <;> decide +kernel
  · obtain rfl : i = 0 := by cases p <;> exact Nat.lt_one_iff.mp hi
    cases p <;> decide +kernel
example : good exDecsS := by
  refine ⟨⟨by decide +kernel, fun p => by cases p <;> decide +kernel, fun p c h => ?_, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  rw [ex_cellS h]; cases p <;> exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
example : few exDecsS := ⟨fun _ => 1, fun p c h => by rw [ex_cellS h]; cases p <;> decide, by decide⟩
end
