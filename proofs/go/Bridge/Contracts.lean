import Bridge.Fill
import Bridge.Huff1
import Bridge.Huff4
import Bridge.Dec
import Bridge.Exe
import Bridge.Sync
import Bridge.Enc
import TCB.Asm
/-! # The contracts of the assembly's Go declarations

go2lean assumes the contract of a function marked `//lean:trusted`. Here each such contract of an assembly function is proved, from the theorems of the other files of `Bridge` and what
`TCB/Asm.lean` says of the call. So nobody has to compare what the Go comments ask for and promise with what is proved of the assembly. -/
open Go2Lean Std.WP Zstd Zstd.Asm Bridge
open VG (Mem Addr Region)

namespace Zstd
theorem arch_kind {b : Bool} : arch (AMD64.kind b) = .amd64 := by cases b <;> rfl
end Zstd

namespace zstdgo
theorem ok_of {g g' : Fse.Vars} {x : List Nat} (e : { g with stateTable := [] } = { g' with stateTable := [] }) (h : g.Ok x) : g'.Ok x := by
  cases g; cases g'; simp only [Fse.Vars.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl⟩ := e
  exact ⟨h.valid, h.norm, h.dt, h.ext⟩
theorem built_of {g g1 g' g1' : Fse.Vars} {x x' : List Nat} {r : Int} (e : { g with stateTable := [] } = { g' with stateTable := [] }) (e1 : { g1 with stateTable := [] } = { g1' with stateTable := [] })
    (l : g1'.stateTable.length = g'.stateTable.length) (h : g.Built g1 x x' r) : g'.Built g1' x x' r := by
  cases g; cases g'; cases g1; cases g1'; simp only [Fse.Vars.mk.injEq] at e e1
  obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl⟩ := e
  obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl⟩ := e1
  exact ⟨h.ret, h.dt, h.table, h.rest, l, h.same, h.ext⟩
theorem fseDecoder.fillDtable.contract (h : IsAsm) : spec := by
  refine fun d x => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨⟨hd, hx⟩, z1⟩, z2⟩, z3⟩, ok⟩ => ?_
  rcases d with _ | d; · exact absurd rfl hd
  rcases x with _ | x; · exact absurd rfl hx
  obtain ⟨P, s, ctx, ext, a, m, m', at_, e1, e2, ran, e, err, e3, e4, e5, e6⟩ := h d x ((Nat.pow_le_pow_iff_right (a := 2) (by decide)).1 (by
    have a := ok.dt; have z := Int.ofNat_inj.1 z1
    simp only [List.length_map, Array.length_toList] at a; exact Nat.le_trans a (Nat.le_of_eq z))) (Int.ofNat_inj.1 z1) (Int.ofNat_inj.1 z2) z3
  -- The decoder of the model with what `stateTable` has in memory.
  have s0 : (Fse.vars m s).stateTable = nums 2 m (s + 4100) 256 := by rw [Fse.vars]
  obtain ⟨d', hd'⟩ := fields_with d (fields d).dt (nums 2 m (s + 4100) 256) (fun v hv => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv; exact u.toNat_lt) (fun v hv => nums_lt v hv)
    (by simpa [fields] using d.dt.size_lt) (by rw [nums_length]; decide)
  have hm : Fse.vars m s = fields d' := by
    rw [hd', ← s0]; revert e1; generalize Fse.vars m s = g; generalize fields d = g'; intro e1
    cases g; cases g'; simp only [Fse.Vars.mk.injEq] at e1 ⊢; simp_all
  have q : { fields d' with stateTable := [] } = { fields d with stateTable := [] } := by rw [← hm]; exact e1
  suffices r : (m'.readW (P + 16) 64).toInt = 0 ∧ (∃ e, Fse.vars m' s = fields e ∧ asmBuilt d' e x) ∧ nums 8 m' ext 53 = exts x by
    obtain ⟨r0, ⟨e', r1, r2⟩, r3⟩ := r
    rw [r1] at e5
    exact ⟨_, e3 r3, ⟨Option.some_ne_none _, e4 r0⟩, built_of q e5 (by simpa [fields] using e6) r2⟩
  have ok' : asmOk d' x := ok_of q.symm ok
  cases ran with
  | amd64 _ rd wr sp n => exact (n _ (fillDtable_amd64 at_ hm e2 ok' rd wr sp)).1
  | arm64 rd wr sp n => exact (n _ (fillDtable_arm64 at_ hm e2 ok' rd wr sp)).1
end zstdgo

namespace huffgo
open Zstd.Huff
theorem loop1 {z : Z} {f} (h : IsLoop1 z f) {d : Decoder} {b : bitReaderShifted} {dst : Slice UInt8} (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log) (hf : full b b.«in»)
    (h1 : b.«in».data.size < 2 ^ 45) (h2 : 0 < dst.data.size) (h3 : dst.data.size < 2 ^ 45) : ∃ c dst' k, f (some d) (some b) dst = .ok (k, some c, dst') ∧ eq c.«in» b.«in» ∧ looped d b c dst dst' k := by
  obtain ⟨P, w, a, m, m', at_, hold, ran, e⟩ := h d b dst hv hz hf h1 h2 h3
  suffices r : (Holds w m' d (reader w m' b) (slice m' w.out dst.data.size dst.size_lt) ∧ Others w dst m m') ∧ looped d b (reader w m' b) dst (slice m' w.out dst.data.size dst.size_lt) (int m' (w.ctx + 40)) from
    ⟨_, _, _, e r.1, rfl, r.2⟩
  cases ran with
  | amd64 bmi2 rd wr sp n => exact (n _ (loop_amd64 bmi2 at_ hold hv hz hf rd wr sp)).1
  | arm64 rd wr sp n => exact (n _ (loop_arm64 at_ hold hv hz hf rd wr sp)).1
theorem loop4 {z : Z} {f} (h : IsLoop4 z f) {d : Decoder} {br : Slice bitReaderShifted} {dst src : Slice UInt8} {ev limit : Int64} (hv : valid d) (hz : d.actualTableLog.toNat ≤ z.log)
    (ha : asked4 br dst ev limit src) (h1 : 0 < limit.toInt) (h2 : dst.data.size < 2 ^ 45) (h3 : src.data.size < 2 ^ 45) :
    ∃ c dst' k, f (some d) br dst ev limit src = .ok (k, c, dst') ∧ looped4 d br c dst dst' ev limit src k := by
  obtain ⟨P, w, a, m, m', at_, hold, ran, e⟩ := h d br dst ev limit src hv hz ha h1 h2 h3
  suffices r : (Holds4 w m' d (readers w m' br) (slice m' w.out dst.data.size dst.size_lt) src ∧ Others4 w dst a P m m') ∧
      looped4 d br (readers w m' br) dst (slice m' w.out dst.data.size dst.size_lt) ev limit src (int m' (w.ctx + 40)) from ⟨_, _, _, e r.1, r.2⟩
  cases ran with
  | amd64 bmi2 rd wr sp n => exact (n _ (loop4_amd64 bmi2 at_ hold hv hz ha rd wr sp)).1
  | arm64 rd wr sp n => exact (n _ (loop4_arm64 at_ hold hv hz ha rd wr sp)).1
macro "z_loop1 " h:ident : tactic => `(tactic| (
  refine fun d br dst => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨⟨⟨⟨hd, hb⟩, hv⟩, hz⟩, hf⟩, h1⟩, h2⟩, h3⟩ => ?_
  rcases d with _ | d; · exact absurd rfl hd
  rcases br with _ | b; · exact absurd rfl hb
  obtain ⟨c, dst', k, e, r1, r2⟩ := loop1 $h hv (Int.ofNat_le.1 hz) hf (Int.ofNat_lt.1 h1) (Int.ofNat_lt.1 h2) (Int.ofNat_lt.1 h3)
  exact ⟨_, e, ⟨Option.some_ne_none _, r1⟩, r2⟩))
macro "z_loop4 " h:ident : tactic => `(tactic| (
  refine fun d br dst ev limit src => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨⟨⟨hd, hv⟩, hz⟩, ha⟩, h1⟩, h2⟩, h3⟩ => ?_
  rcases d with _ | d; · exact absurd rfl hd
  obtain ⟨c, dst', k, e, r⟩ := loop4 $h hv (Int.ofNat_le.1 hz) ha h1 (Int.ofNat_lt.1 h2) (Int.ofNat_lt.1 h3)
  exact ⟨_, e, r⟩))
theorem Decoder.decompress1x_4b_main_loop_asm.contract (h : IsAsm) : spec := by z_loop1 h
theorem Decoder.decompress1x_8b_main_loop_asm.contract (h : IsAsm) : spec := by z_loop1 h
theorem Decoder.decompress1x_main_loop_asm.contract (h : IsAsm) : spec := by z_loop1 h
theorem Decoder.decompress4x_4b_main_loop_asm.contract (h : IsAsm) : spec := by z_loop4 h
theorem Decoder.decompress4x_8b_main_loop_asm.contract (h : IsAsm) : spec := by z_loop4 h
theorem Decoder.decompress4x_main_loop_asm.contract (h : IsAsm) : spec := by z_loop4 h
end huffgo

namespace decgo
theorem sequenceDecs.decodeAsm.contract (h : IsAsm) : spec := by
  refine fun s q one => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, h4⟩, g⟩, h0⟩, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, hf⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  obtain ⟨P, w, a, m, m', at_, hold, ran, e⟩ := h s q one h1 h2 h3 h4 g (Int.ofNat_lt.1 h5) (Int.ofNat_lt.1 h6) (Int.ofNat_lt.1 h7) (Int.ofNat_lt.1 h8)
  have h0 : s.seqSize = 0 := Int64.toInt_inj.1 h0
  have hz : (if one then Dec.Fills.one else .two) = .one → few s := by cases one with | true => exact fun _ => hf rfl | false => intro h; cases h
  suffices r : (Holds w m' (behind w.toSource m' s) (seqsOf m' w.seqs q) ∧ Others w q a P m m') ∧
      gives s (behind w.toSource m' s) (seqsOf m' w.seqs q) (int m' (P + 24)) (int m' (w.ctx + 96)) (int m' (w.ctx + 128)) from
    ⟨_, e r.1, ⟨⟨Option.some_ne_none _, Option.some_ne_none _⟩, congrArg Int.ofNat seqsOf_size⟩, r.2⟩
  cases ran with
  | amd64 bmi2 rd wr sp n => exact (n _ (decode_amd64 bmi2 _ at_ hold g h0 hz h6 h7 rd wr sp)).1
  | arm64 rd wr sp n => exact (n _ (decode_arm64 _ at_ hold g h0 hz h6 h7 rd wr sp)).1

theorem executeSimpleAsm.contract (h : IsAsm) : spec := by
  refine fun q out hist lits t win c l safe => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨⟨⟨⟨ha, h0⟩, ht⟩, hw⟩, hi⟩, hl⟩, hc⟩, hs, ⟨⟨hq, hh⟩, l2⟩, c2⟩ => ?_
  obtain ⟨P, w, a, m, m', at_, hold, ran, e⟩ := h q out hist lits t win c l safe (Int.ofNat_lt.1 hq) (Int.ofNat_lt.1 hh) h0 ht hw hc c2 hl l2 (fun h => (hs (by rw [h]; decide)).1)
  have hz : (if safe then Copy.Slack.exact else .over) = .over → slack q t c := by
    cases safe with | true => intro h; cases h | false => exact fun _ => (hs (by decide)).2
  suffices r : HoldsX w m' q (slice m' w.out out.data.size out.size_lt) hist lits ∧ (m' (P + 8) ≠ 0 → 0 ≤ (int m' (w.ctx + 104)).toInt ∧ 0 ≤ (int m' (w.ctx + 112)).toInt ∧
        runs q out hist lits (slice m' w.out out.data.size out.size_lt) t win (int m' (w.ctx + 104)) (int m' (w.ctx + 112))) ∧
      (m' (P + 8) = 0 → fails q out hist lits t win ∧ 0 ≤ (int m' (w.ctx + 24)).toInt ∧ (int m' (w.ctx + 24)).toInt < q.data.size) from
    ⟨_, e r.1, congrArg Int.ofNat slice_size, fun h => have ⟨a, b, c⟩ := r.2.1 (of_decide_eq_true h); ⟨⟨a, b⟩, c⟩, fun h => have ⟨a, b, c⟩ := r.2.2 (Classical.not_not.1 fun x => h (decide_eq_true x)); ⟨⟨a, b⟩, c⟩⟩
  cases ran with
  | amd64 bmi2 rd wr sp n => rw [arch_kind] at at_ wr; exact (n _ (execute_amd64 _ at_ hold ha h0 hi hc hz hw hq rd wr sp)).1
  | arm64 rd wr sp n => exact (n _ (execute_arm64 _ at_ hold ha h0 hi hc hz hw hq rd wr sp)).1

theorem sequenceDecs.decodeSyncAsm.contract (h : IsAsm) : spec := by
  refine fun s hist out win safe one => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, h4⟩, g⟩, h0⟩, ⟨⟨⟨⟨h5, h6⟩, h7⟩, hw⟩, hf⟩, ⟨⟨⟨⟨hh, h8⟩, l2⟩, c2⟩, st⟩, ⟨⟨r1, r2⟩, l1⟩, hu⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  have ho : out.data.size < 2 ^ 45 := Int.ofNat_lt.1 (Int.lt_of_le_of_lt r2 c2)
  have r1 : s.out.data.size ≤ out.data.size := Int.ofNat_le.1 r1
  obtain ⟨P, w, a, m, m', at_, hold, ran, ll, ml, mo, e⟩ := h s hist out win safe one h1 h2 h3 h4 g h5 h6 (Int.ofNat_lt.1 h7) hw (Int.ofNat_lt.1 hh) (Int.ofNat_lt.1 h8) ho st r1 l1 l2
    (fun h => hu (by rw [h]; decide))
  have h0 : s.seqSize = 0 := Int64.toInt_inj.1 h0
  suffices r : (HoldsS w m' (behind w.toSource m' s) hist ∧ OthersS w s out.data.size a P m m') ∧ syncs s (behind w.toSource m' s) hist (slice m' w.out out.data.size out.size_lt) win safe
      (int m' (P + 24)) (int m' (w.ctx + 136)) (int m' (w.ctx + 168)) (int m' (w.ctx + 104)) from
    ⟨_, e r.1, ⟨⟨Option.some_ne_none _, Option.some_ne_none _⟩, congrArg Int.ofNat slice_size⟩, r.2⟩
  cases ran with
  | amd64 bmi2 rd wr sp n => exact (n _ (decodeSync_amd64 bmi2 safe one at_ hold g h0 hf h6 h7 r1 out.size_lt rd wr sp)).1
  | arm64 rd wr sp n => exact (n _ (decodeSync_arm64 safe one at_ hold g h0 hf h6 h7 r1 out.size_lt rd wr sp)).1
end decgo

namespace encgo
open Zstd.Enc
theorem encodeSeqsChunk.contract (h : IsAsm) : spec := by
  refine fun seqs last stop out b t1 t2 t3 n1 n2 n3 s1 s2 s3 => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, f⟩ => ?_
  have c1 : t1.data.size = 256 := Int.ofNat_inj.1 c1
  have c2 : t2.data.size = 256 := Int.ofNat_inj.1 c2
  have c3 : t3.data.size = 256 := Int.ofNat_inj.1 c3
  have a1 : -1 ≤ stop.toInt := by omega
  -- A table that is good for a sequence is not empty.
  have some' : ∀ p : Part, 0 < ((inp (tabs seqs t1 t2 t3 n1 n2 n3)).next p).length := by
    obtain ⟨ok, o1, o2⟩ := f
    intro p; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (o2 p _ 0 (o1 p) (by omega)).2.2.1
  have p1 := some' .off; have p2 := some' .ml; have p3 := some' .ll
  simp only [List.length_map, Array.length_toList] at p1 p2 p3
  obtain ⟨P, w, a, m, m', at_, hold, ran, e⟩ := h seqs last stop out b t1 t2 t3 n1 n2 n3 s1 s2 s3 (Int.ofNat_lt.1 a4) a1 a2 a3 b1 (by have : (out.data.size : Int) = out.size := rfl; omega) (Int.ofNat_lt.1 b3) c1 c2 c3
    p1 (Int.ofNat_le.1 c4) p2 (Int.ofNat_le.1 c5) p3 (Int.ofNat_le.1 c6)
  have h256 : ∀ p, ((tabs seqs t1 t2 t3 n1 n2 n3).tt p).data.size = 256 := fun p => by cases p <;> assumption
  suffices r : Holds w m' (tabs seqs t1 t2 t3 n1 n2 n3) (slice m' w.out out.data.size out.size_lt) ∧ 0 ≤ (waiting w m').pos.toInt ∧ wroteP (tabs seqs t1 t2 t3 n1 n2 n3) stop last (three s1 s2 s3) out b (states w m') (slice m' w.out out.data.size out.size_lt) (waiting w m') from
    ⟨_, e r.1, ⟨congrArg Int.ofNat slice_size, r.2.1⟩, r.2.2⟩
  cases ran with
  | amd64 bmi2 rd wr sp n => exact (n _ (encode_amd64 bmi2 at_ hold a1 a2 a3 b1 b2 (Int.ofNat_le.1 b4) b5 h256 f rd wr sp)).1
  | arm64 rd wr sp n => exact (n _ (encode_arm64 at_ hold a1 a2 a3 b1 b2 (Int.ofNat_le.1 b4) b5 h256 f rd wr sp)).1
end encgo
