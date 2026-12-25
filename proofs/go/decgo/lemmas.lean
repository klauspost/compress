import decgo.decgo_gen
import Bridge.Tac
import Bridge.Slice
open Go2Lean Std.WP Bridge Zstd.Dec
set_option experimental.vcgen true
namespace decgo
/-- What the contracts say of the decoder. -/
abbrev inp (s : sequenceDecs) : In := (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In)
abbrev outp (t : sequenceDecs) (seqs : Slice seqVals) (ret iteration litRemain : Int64) : Out := ⟨ret.toInt, (t.br.getD default).value.toNat, (t.br.getD default).cursor.toBitVec.toNat, (t.br.getD default).bitsRead.toNat, ⟨(t.prevOffset.data[0]!).toBitVec.toNat, (t.prevOffset.data[1]!).toBitVec.toNat, (t.prevOffset.data[2]!).toBitVec.toNat⟩, (seqs.data.toList.map fun q => (⟨q.ll.toBitVec.toNat, q.ml.toBitVec.toNat, q.mo.toBitVec.toNat⟩ : Zstd.Seq.Seq)), iteration.toInt, litRemain.toInt, t.seqSize.toInt⟩
variable {s t : sequenceDecs} {seqs q : Slice seqVals} {ret it lr : Int64}

theorem good_zero (h : good s) : good { s with seqSize := 0 } := h
theorem few_zero {o m l : fseDecoder} (h : good s) (ho : s.offsets.fse = some o) (hm : s.matchLengths.fse = some m) (hl : s.litLengths.fse = some l)
    (e : decide (s.maxBits + o.actualTableLog + m.actualTableLog + l.actualTableLog ≤ 56) = true) : few { s with seqSize := 0 } := by
  have g : (inp s).Good s.maxBits.toNat := h.1
  have e := UInt8.le_iff_toNat_le.1 (of_decide_eq_true e)
  have a := g.max.2; have b1 := (g.size .off).2; have b2 := (g.size .ml).2; have b3 := (g.size .ll).2
  dsimp only at b1 b2 b3; rw [ho] at b1; rw [hm] at b2; rw [hl] at b3; simp only [Option.getD_some] at b1 b2 b3
  simp only [UInt8.toNat_add, UInt8.reduceToNat] at e
  refine g.few ?_
  dsimp only; rw [ho, hm, hl]; simp only [Option.getD_some]; omega
theorem index (h : gives { s with seqSize := 0 } t q ret it lr) (hn : (q.data.size : Int) = seqs.data.size) (hs : (seqs.data.size : Int) < 1099511627776) (hr : ¬ ret = 0) :
    0 ≤ (q.len - it - 1).toInt ∧ (q.len - it - 1).toInt < q.data.size := by
  have a := In.Gives.index h.1 (fun e : ret.toInt = 0 => hr (Int64.toInt_inj.1 e))
  dsimp only at a
  have b : (q.len).toInt = q.data.size := Slice.toInt_len q
  have : (q.len - it - 1).toInt = q.data.size - it.toInt - 1 := by
    rw [Int64.toInt_sub, Int64.toInt_sub, b, show Int64.toInt 1 = 1 from rfl, Int.bmod_eq_of_le (n := q.data.size - it.toInt), Int.bmod_eq_of_le] <;> omega
  omega
theorem sum (g : good s) (h : gives { s with seqSize := 0 } t q ret it lr) (hn : (q.data.size : Int) = seqs.data.size) (hs : (seqs.data.size : Int) < 1099511627776)
    (hl : (s.literals.data.size : Int) < 1099511627776) (e : (inp s).decoded q.data.size s.literals.data.size ≠ none) : (t.seqSize + lr).toInt = t.seqSize.toInt + lr.toInt := by
  obtain ⟨⟨l, x⟩, e⟩ := Option.ne_none_iff_exists'.1 e
  have := In.Gives.sums g.1 h.1 e
  dsimp only at this
  rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega
theorem size_same (hn : (q.data.size : Int) = seqs.data.size) : q.data.size = seqs.data.size := by omega
theorem refused_ret (h : gives { s with seqSize := 0 } t q ret it lr) (hn : (q.data.size : Int) = seqs.data.size) (hr : ¬ ret = 0) : refused s seqs := by
  have := In.Gives.refused (m := min s.windowSize.toInt.toNat 131072) h.1 fun _ => .inl (fun e : ret.toInt = 0 => hr (Int64.toInt_inj.1 e))
  rw [size_same hn] at this; exact this
theorem refused_lits (h : gives { s with seqSize := 0 } t q ret it lr) (hn : (q.data.size : Int) = seqs.data.size) (hr : lr < 0) : refused s seqs := by
  have := In.Gives.refused (m := min s.windowSize.toInt.toNat 131072) h.1 fun _ => .inr (.inl (Int64.lt_iff_toInt_lt.1 hr))
  rw [size_same hn] at this; exact this
theorem refused_size (g : good s) (h : gives { s with seqSize := 0 } t q ret it lr) (hn : (q.data.size : Int) = seqs.data.size) (hs : (seqs.data.size : Int) < 1099511627776)
    (hl : (s.literals.data.size : Int) < 1099511627776) (hw : 0 ≤ s.windowSize.toInt) (hr : min s.windowSize 131072 < t.seqSize + lr) : refused s seqs := by
  have := In.Gives.refused (m := min s.windowSize.toInt.toNat 131072) h.1 fun e => .inr (.inr (.inl (by
    have a := sum g h hn hs hl e
    have b := Int64.lt_iff_toInt_lt.1 hr; rw [min_int, a, show Int64.toInt 131072 = 131072 from rfl] at b
    dsimp only; omega)))
  rw [size_same hn] at this; exact this
theorem refused_used (h : gives { s with seqSize := 0 } t q ret it lr) (hn : (q.data.size : Int) = seqs.data.size) (hr : ¬ ((t.br.getD default).bitsRead.toNat : Int) = 64) : refused s seqs := by
  have := In.Gives.refused (m := min s.windowSize.toInt.toNat 131072) h.1 fun _ => .inr (.inr (.inr (by dsimp only; omega)))
  rw [size_same hn] at this; exact this
theorem done_all {b : Option bitReader} (g : good s) (h : gives { s with seqSize := 0 } t q ret it lr) (hn : (q.data.size : Int) = seqs.data.size) (hs : (seqs.data.size : Int) < 1099511627776)
    (hl : (s.literals.data.size : Int) < 1099511627776) (hw : 0 ≤ s.windowSize.toInt) (hr : ret = 0) (hm : ¬ min s.windowSize 131072 < t.seqSize + lr)
    (hu : ((t.br.getD default).bitsRead.toNat : Int) = 64) : done' s { t with br := b, seqSize := t.seqSize + lr } q :=
  ⟨In.Gives.done (m := min s.windowSize.toInt.toNat 131072) h.1 (by subst hr; rfl) (by dsimp only; omega) (fun e => sum g h hn hs hl e) (by
    rw [Int64.lt_iff_toInt_lt, min_int, show Int64.toInt 131072 = 131072 from rfl] at hm; dsimp only; omega), by rw [h.2], by rw [h.2]⟩
end decgo
