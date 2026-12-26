import zstdgo.lemmas
import Bridge.TableFacts
/-! zstd's `readNCount` and the assembly of `buildDtable` fit together: what the one checks is what the other's proof assumes. -/
open Go2Lean Std.WP
set_option experimental.vcgen true
namespace zstdgo

theorem Valid_of {a : Slice Int16} {n : UInt16} {l : UInt8} (h : valid a n l) : Zstd.Fse.Valid l.toNat ((a.data.toList.map Int16.toInt).take n.toNat) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [← List.map_take]
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h5 q hq
  · rw [List.map_map]; exact h6

/-- The checks of `readNCount`, and the lengths of Go's arrays, are all that the assembly asks for. -/
theorem asmOk_of {d : fseDecoder} {x : symbolExt} (h : valid d.norm d.symbolLen d.actualTableLog) (hs : d.symbolLen.toNat ≤ 53) (hd : d.dt.data.size = 512)
    (hx : full x) : asmOk d x := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h'
  have hx : x.data.size = 53 := hx
  refine ⟨Valid_of h, ?_, ?_, ?_⟩
  · simp only [List.length_map, Array.length_toList]; omega
  · simp only [List.length_map, Array.length_toList, hd]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h2) (by decide)
  · simp only [List.length_map, Array.length_toList]; omega

theorem table_of {d e : fseDecoder} {x : symbolExt} (h : asmBuilt d e x) : table e x := by
  obtain ⟨-, -, ht, -, -, ⟨s1, s2, -, s4, -⟩, -⟩ := h
  simp only [] at s1 s2 s4 ht
  intro u hu
  simp only [Zstd.Fse.Vars.probs] at *
  rw [s1, s2, s4]; exact ht u (s2 ▸ hu)

theorem len_of {d e : fseDecoder} {x : symbolExt} (h : asmBuilt d e x) : e.symbolLen = d.symbolLen :=
  UInt16.toNat_inj.1 h.same.1

theorem table_maxBits {d : fseDecoder} {x : symbolExt} {v : UInt8} (h : table d x) : table { d with maxBits := v } x := h

/-- The contract that go2lean trusts for the assembly can be kept: some result meets it whenever its condition holds. -/
theorem fillDtable_possible {d : fseDecoder} {x : symbolExt} (h : asmOk d x) : ∃ e, asmBuilt d e x := by
  have hd := h.dt
  simp only [List.length_map, Array.length_toList] at hd
  let w (u : Nat) : UInt64 := if u < 2 ^ d.actualTableLog.toNat then
      ⟨Zstd.Fse.cellWord ((x.data.toList.map (·.toNat)).getD (Zstd.Fse.cell d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u).sym 0)
        (Zstd.Fse.cell d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat) u) |> BitVec.ofNat 64⟩
    else d.dt.data.getD u 0
  refine ⟨{ d with dt := ⟨Array.ofFn (n := d.dt.data.size) fun i => w i, by simpa using d.dt.size_lt⟩ }, rfl, by simp, ?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · intro u hu
    simp only at hu
    have hu' : u < d.dt.data.size := by omega
    simp only [Zstd.Fse.Vars.probs, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getElem?_ofFn, hu', dite_true, Option.map_some, Option.getD_some, w, hu, ite_true]
    simp only [UInt64.toNat, BitVec.toNat_ofNat, Zstd.Fse.cellWord]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · intro u hu
    simp only at hu
    have hn : ¬ u < 2 ^ d.actualTableLog.toNat := by omega
    by_cases hu' : u < d.dt.data.size
    · simp [List.getD_eq_getElem?_getD, w, hn, hu', Array.getD]
    · simp [List.getD_eq_getElem?_getD, hu']

theorem conv_len (n : UInt16) : (conv n : Int64).toInt = n.toNat := by
  have := n.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem small {n : UInt16} (h : ¬ (53 : Int64) < conv n) : n.toNat ≤ 53 := by
  rw [Int64.lt_iff_toInt_lt, conv_len] at h
  have : (53 : Int64).toInt = 53 := rfl
  omega
theorem big {n : UInt16} (h : (53 : Int64) < conv n) (h' : (n.toNat : Int) ≤ 53) : False := by
  rw [Int64.lt_iff_toInt_lt, conv_len] at h
  have : (53 : Int64).toInt = 53 := rfl
  omega
theorem last {n : UInt16} (h : 0 < n) : (n - 1).toNat = n.toNat - 1 := by
  have := UInt16.lt_iff_toNat_lt.1 h
  have e : (1 : UInt16).toNat = 1 := rfl
  rw [UInt16.toNat_sub_of_le _ _ (by rw [UInt16.le_iff_toNat_le, e]; exact this), e]

/-- The last symbol has an entry in `ext`. -/
theorem in_ext {d e : fseDecoder} {x : symbolExt} (h : asmBuilt d e x) (hs : d.symbolLen.toNat ≤ 53) (hx : full x) (h0 : 0 < e.symbolLen) :
    (conv (e.symbolLen - 1) : Int64).toInt < (x.size : Int) := by
  have hx : x.data.size = 53 := hx
  have hl := congrArg UInt16.toNat (len_of h)
  rw [conv_len, last h0, Slice.size, hx, Int.ofNat_lt]; omega

theorem kept_of {d e : fseDecoder} {x : symbolExt} (h : asmBuilt d e x) : kept d e :=
  ⟨len_of h, UInt8.toNat_inj.1 h.same.2.1, h.same.2.2.2.1⟩
theorem kept_maxBits {d e : fseDecoder} {v : UInt8} (h : kept d e) : kept d { e with maxBits := v } := h
theorem size_of {d e : fseDecoder} {x : symbolExt} (h : asmBuilt d e x) (hs : (d.dt.data.size : Int) = 512) : (e.dt.data.size : Int) = 512 := by
  have := h.dt; simp only [List.length_map, Array.length_toList] at this; omega
/-- `addBits` of the last symbol. -/
theorem most_of {e : fseDecoder} {x : symbolExt} {v : UInt8} (h0 : 0 < e.symbolLen) (hx : (conv (e.symbolLen - 1) : Int64).toInt < (x.size : Int))
    (hv : v.toNat = (x.data[(conv (e.symbolLen - 1) : Int64).toInt.toNat]!).toNat / 256 % 256) : most { e with maxBits := v } x := by
  intro _
  dsimp only
  rw [hv, conv_len, last h0, Int.toNat_natCast]
  rw [conv_len, last h0] at hx
  have hx : e.symbolLen.toNat - 1 < x.data.size := by exact_mod_cast hx
  simp [List.getD_eq_getElem?_getD, hx]
theorem most_none {e : fseDecoder} {x : symbolExt} {v : UInt8} (h0 : ¬ 0 < e.symbolLen) : most { e with maxBits := v } x :=
  fun h => absurd (UInt16.lt_iff_toNat_lt.2 (show (0 : UInt16).toNat < e.symbolLen.toNat from h)) h0
theorem conv_byte (w : UInt64) : (conv (w >>> 8) : UInt8).toNat = w.toNat / 256 % 256 := by
  have e : (w >>> 8).toNat = w.toNat / 256 := by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  have := w.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt, e]; simp; omega
theorem fseDecoder.buildDtable.correct : fseDecoder.buildDtable.spec := by
  intro s ext
  vcgen [fseDecoder.buildDtable, decSymbol.addBits']
  all_goals go_zeta
  all_goals (try dsimp only at *) <;> (try subst_vars)
  all_goals (try simp only [Option.getD_some, Option.some.injEq, reduceCtorEq, not_false_eq_true, true_and, and_true] at *) <;> (try subst_vars)
  all_goals (try dsimp only at *)
  all_goals z_ands
  -- Each `skip` leaves what is missing, so that Lean shows it if the code is wrong.
  all_goals first
    | with_reducible assumption
    | exact table_of (by assumption)
    | exact table_maxBits (table_of (by assumption))
    | exact table_maxBits (table_maxBits (table_of (by assumption)))
    | (refine asmOk_of ?_ ?_ ?_ ?_ <;> first | with_reducible assumption | exact small (by assumption) | exact Int.ofNat.inj (by assumption) | skip)
    | (refine in_ext (by assumption) ?_ ?_ (by assumption) <;> first | with_reducible assumption | exact small (by assumption) | skip)
    | (rw [conv_len]; omega)
    | exact (big (by assumption) (by assumption)).elim
    | with_reducible exact kept_maxBits (kept_of (by assumption))
    | with_reducible exact size_of (by assumption) (by assumption)
    | exact congrArg Int.ofNat (by assumption : valid _ _ _).2.2.2.1
    | exact most_none (by assumption)
    | (refine most_of (by assumption) ?_ (conv_byte _); refine in_ext (by assumption) ?_ ?_ (by assumption) <;> first | with_reducible assumption | exact small (by assumption) | skip)
    | (simp_all; done)
    | skip
go_spec fseDecoder.buildDtable.correct

/-- The table that `buildDtable` makes is one that the decoders can use. -/
theorem good_of {t : UInt8} {d e : fseDecoder} {x : symbolExt} (v : valid d.norm d.symbolLen d.actualTableLog) (n : known t d.symbolLen) (r : rows t x) (h : table e x) (m : most e x) (k : kept d e)
    (hs : (e.dt.data.size : Int) = 512) : good t e := by
  obtain ⟨k1, k2, k3⟩ := k
  have v' : Zstd.Fse.Valid e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat) := by rw [k1, k2, k3]; exact Valid_of v
  have l : ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat).length = e.symbolLen.toNat := by
    have a := v.2.2.1; have b := v.2.2.2.1
    rw [k1, k3, List.length_take, List.length_map, Array.length_toList]; omega
  have n : e.symbolLen.toNat ≤ Zstd.Dec.codes (Zstd.Dec.part t.toNat) := by rw [k1]; exact n
  have w : ∀ y ∈ x.data.toList.map (·.toNat), y < 2 ^ 64 := by intro y hy; obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact z.toNat_lt
  have mk := Zstd.Dec.made_of v' (by rw [l]; exact n) r w h
  refine ⟨mk, mk.good v' (by rw [l]; exact n) (by simpa using Int.ofNat.inj hs) ?_⟩
  have pos : 0 < e.symbolLen.toNat := by
    have := (Zstd.Dec.cell_ok v' (Nat.two_pow_pos _)).1; omega
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (Zstd.Dec.row_some (Zstd.Dec.part t.toNat) (e.symbolLen.toNat - 1) (by omega))
  refine ⟨q, by rw [l]; exact hq, ?_⟩
  rw [m pos]
  exact congrArg Zstd.Seq.Cell.extra (r _ _ hq)
/-- `buildDtable` leaves what was read. -/
theorem read_kept {l : Slice UInt8} {i j : Int64} {d e : fseDecoder} (k : kept d e) (h : read l i d j) : read l i e j := by
  obtain ⟨k1, k2, k3⟩ := k
  unfold read at *
  rw [k1, k2, k3]; exact h
theorem fseDecoder.readAndBuild.of (h : fseDecoder.readNCount.spec) : fseDecoder.readAndBuild.spec := by
  intro s b t ext
  vcgen [fseDecoder.readAndBuild, h]
  all_goals first
    | (simp_all; done)
    | (rename_i _ d _ _ _ _ _ _ _
       first
         | (refine good_of (d := d.getD default) (x := ext.getD default) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | (simp_all; done) | skip)
         | (refine read_kept (d := d.getD default) ?_ ?_ <;> first | (simp_all; done) | skip))
    | skip
end zstdgo
