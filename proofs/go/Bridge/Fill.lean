import Bridge.Asm
import zstdgo.zstdgo_gen
/-! The contract that go2lean trusts for `fillDtable` is what the assembly does, on both processors: started with a decoder `d` of go2lean's model in memory,
`buildDtable_asm` returns 0 and leaves in memory a decoder `e` with `asmBuilt d e x`. Not proved: `Zstd.Fse.At`, that `fillDtable` sets the pointers to the fields
of `s`, and that Go's objects are apart. -/
open Zstd Zstd.Asm Zstd.Fse
namespace zstdgo

/-- The values in a decoder of go2lean's model. -/
def fields (d : fseDecoder) : Vars :=
  ⟨d.dt.data.toList.map (·.toNat), d.symbolLen.toNat, d.actualTableLog.toNat, d.maxBits.toNat, d.stateTable.data.toList.map (·.toNat), d.norm.data.toList.map (·.toInt), d.preDefined.toNat⟩
def exts (x : symbolExt) : List Nat := x.data.toList.map (·.toNat)

theorem read_lt (m : VG.Mem) (a : VG.Addr) (w : Nat) : (m.read a w).toNat < 2 ^ (8 * w) := (m.read a w).isLt
theorem nums_lt {w m a n} : ∀ v ∈ nums w m a n, v < 2 ^ (8 * w) := by
  intro v hv
  simp only [nums, List.mem_map] at hv
  obtain ⟨i, -, rfl⟩ := hv
  exact read_lt _ _ _

/-- A table and a `stateTable` that are numbers of 64 and 16 bits are ones of the model. -/
theorem fields_with (d : fseDecoder) (a b : List Nat) (ha : ∀ v ∈ a, v < 2 ^ 64) (hb : ∀ v ∈ b, v < 2 ^ 16) (la : a.length < 2 ^ 63) (lb : b.length < 2 ^ 63) :
    ∃ e, fields e = { fields d with dt := a, stateTable := b } := by
  refine ⟨{ d with dt := ⟨(a.map UInt64.ofNat).toArray, by simpa using la⟩, stateTable := ⟨(b.map UInt16.ofNat).toArray, by simpa using lb⟩ }, ?_⟩
  have e1 : (a.map UInt64.ofNat).map (·.toNat) = a := by
    rw [List.map_map]; exact (List.map_congr_left fun v hv => Nat.mod_eq_of_lt (ha v hv)).trans (List.map_id _)
  have e2 : (b.map UInt16.ofNat).map (·.toNat) = b := by
    rw [List.map_map]; exact (List.map_congr_left fun v hv => Nat.mod_eq_of_lt (hb v hv)).trans (List.map_id _)
  simp only [fields, e1, e2]

/-- What the assembly leaves in memory is a decoder of the model. -/
theorem model_of {m m' : VG.Mem} {s ext : VG.Addr} {d : fseDecoder} {x : symbolExt} {r : Int} (hd : vars m s = fields d) (hx : nums 8 m ext 53 = exts x)
    (h : (vars m s).Built (vars m' s) (nums 8 m ext 53) (nums 8 m' ext 53) r) : r = 0 ∧ (∃ e, vars m' s = fields e ∧ asmBuilt d e x) ∧ nums 8 m' ext 53 = exts x := by
  have h0 := h.ret
  refine ⟨h0, ?_, h.ext.trans hx⟩
  subst h0
  obtain ⟨e, he⟩ := fields_with d (nums 8 m' s 512) (nums 2 m' (s + 4100) 256) (fun v hv => nums_lt v hv) (fun v hv => nums_lt v hv)
    (by rw [nums_length]; decide) (by rw [nums_length]; decide)
  have he : vars m' s = fields e := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := h.same
    rw [he, ← hd]
    have h1 : (vars m' s).dt = nums 8 m' s 512 := by rw [vars]
    have h2 : (vars m' s).stateTable = nums 2 m' (s + 4100) 256 := by rw [vars]
    rw [← h1, ← h2]
    generalize vars m' s = a at s1 s2 s3 s4 s5
    generalize vars m s = b at s1 s2 s3 s4 s5
    cases a; cases b; simp_all
  refine ⟨e, he, ?_⟩
  have h' := h
  rw [hd, he, h.ext, hx] at h'
  exact h'

/-- amd64 -/
theorem fillDtable_amd64 {P s ctx ext : VG.Addr} {v : VG.X86_64.State} {d : fseDecoder} {x : symbolExt} (at_ : At P v.mem s ctx ext 53)
    (hd : vars v.mem s = fields d) (hx : nums 8 v.mem ext 53 = exts x) (ok : asmOk d x)
    (rd : v.rd = (given v.mem s ctx ext).rd P) (wr : v.wr = (given v.mem s ctx ext).wr P) (sp : (v.gpr .rsp).toNat + 8 = P.toNat) :
    VRun AMD64.vexec VG.X86_64.eval AMD64.fse (fun t => ((t.mem.readW (P + 16) 64).toInt = 0 ∧ (∃ e, vars t.mem s = fields e ∧ asmBuilt d e x) ∧ nums 8 t.mem ext 53 = exts x) ∧ t.gpr .rsp = v.gpr .rsp)
      (AMD64.fse .entry) v :=
  (AMD64.buildDtable_go at_ (by rw [hd, hx]; exact ok) rd wr sp).mono fun _ r => ⟨model_of hd hx r.1, r.2⟩
/-- arm64 -/
theorem fillDtable_arm64 {P s ctx ext : VG.Addr} {v : VG.AArch64.State} {d : fseDecoder} {x : symbolExt} (at_ : At P v.mem s ctx ext 53)
    (hd : vars v.mem s = fields d) (hx : nums 8 v.mem ext 53 = exts x) (ok : asmOk d x)
    (rd : v.rd = (given v.mem s ctx ext).rd P) (wr : v.wr = (given v.mem s ctx ext).wr P) (sp : v.sp.toNat + 8 = P.toNat) :
    VRun ARM64.vexec VG.AArch64.eval ARM64.fse (fun t => ((t.mem.readW (P + 16) 64).toInt = 0 ∧ (∃ e, vars t.mem s = fields e ∧ asmBuilt d e x) ∧ nums 8 t.mem ext 53 = exts x) ∧ ARM64.Kept v t)
      (ARM64.fse .entry) v :=
  (ARM64.buildDtable_go at_ (by rw [hd, hx]; exact ok) rd wr sp).mono fun _ r => ⟨model_of hd hx r.1, r.2⟩
end zstdgo
