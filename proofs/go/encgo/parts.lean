import encgo.lemmasr
import encgo.codes
import Bridge.PartFacts
/-! zstd writes a block in parts: how it cuts one, and the repeated offsets of each part. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Seq Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
/-! ### Three repeated offsets -/
theorem three_of {r : Slice UInt32} (h : r.data.size = 3) : ∃ a b c, ∃ l : (#[a, b, c] : Array UInt32).size < 2 ^ 63, r = ⟨#[a, b, c], l⟩ := by
  obtain ⟨⟨l⟩, z⟩ := r
  change l.length = 3 at h
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ := l <;> simp only [List.length_cons, List.length_nil] at h <;> first | omega | exact ⟨a, b, c, z, rfl⟩
theorem number {v : UInt32} (h : 1 ≤ v.toNat) : v = 1 ∨ v = 2 ∨ v = 3 ∨ 3 < v := by
  rw [UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj, ← UInt32.toNat_inj, ← UInt32.toNat_inj]
  show v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 ∨ 3 < v.toNat; omega
theorem one_less {a : UInt32} : (a - 1).toNat = a.toNat - 1 ∧ a.toNat ≠ 0 ∨ a.toNat = 0 ∧ (a - 1).toNat = 2 ^ 32 - 1 := by
  have := a.toNat_lt; rw [UInt32.toNat_sub]; show (2 ^ 32 - 1 + a.toNat) % 2 ^ 32 = _ ∧ _ ∨ _ ∧ (2 ^ 32 - 1 + a.toNat) % 2 ^ 32 = _; omega
theorem three_less {v : UInt32} (h : 3 < v) : 3 < v.toNat ∧ (v - 3).toNat = v.toNat - 3 := by
  have h : 3 < v.toNat := UInt32.lt_iff_toNat_lt.1 h
  have := v.toNat_lt; rw [UInt32.toNat_sub]; refine ⟨h, ?_⟩; show (2 ^ 32 - 3 + v.toNat) % 2 ^ 32 = _; omega
theorem ultraNewRep.correct : ultraNewRep.spec := by
  intro r v z
  refine Go2Lean.Std.triple_of fun ⟨p, q⟩ => ?_
  obtain ⟨a, b, c, l, rfl⟩ := three_of (r := r) (Int.ofNat.inj p)
  have w := one_less (a := a)
  rcases number (Int.ofNat_le.1 q) with rfl | rfl | rfl | h
  · cases z
    · exact ⟨⟨#[a, b, c], l⟩, rfl, by simp [pushed, offset]⟩
    · exact ⟨⟨#[b, a, c], l⟩, rfl, by simp [pushed, offset]⟩
  · cases z
    · exact ⟨⟨#[b, a, c], l⟩, rfl, by simp [pushed, offset]⟩
    · exact ⟨⟨#[c, a, b], l⟩, rfl, by simp [pushed, offset]⟩
  · cases z
    · exact ⟨⟨#[c, a, b], l⟩, rfl, by simp [pushed, offset]⟩
    · exact ⟨⟨#[a - 1, a, b], l⟩, rfl, by simp [pushed, offset]; omega⟩
  · have f := three_less h
    exact ⟨⟨#[v - 3, a, b], l⟩, by rw [ultraNewRep]; simp only [gt_iff_lt, h, ite_true]; rfl, by simp [pushed, offset, f]⟩
theorem repOffset.correct : repOffset.spec := by
  intro r v z
  refine Go2Lean.Std.triple_of fun ⟨⟨p, q⟩, u⟩ => ?_
  obtain ⟨a, b, c, l, rfl⟩ := three_of (r := r) (Int.ofNat.inj p)
  have w := one_less (a := a)
  rcases number (Int.ofNat_le.1 q) with rfl | rfl | rfl | h
  · cases z
    · exact ⟨a, rfl, by simp [meant, offset]⟩
    · exact ⟨b, rfl, by simp [meant, offset]⟩
  · cases z
    · exact ⟨b, rfl, by simp [meant, offset]⟩
    · exact ⟨c, rfl, by simp [meant, offset]⟩
  · cases z
    · exact ⟨c, rfl, by simp [meant, offset]⟩
    · exact ⟨a - 1, rfl, by simp [meant, offset]; omega⟩
  · have := (three_less h).1; omega
go_spec ultraNewRep.correct
go_spec repOffset.correct
/-! ### `resolveReps` -/
abbrev pv (r : Slice UInt32) : Prev := ⟨(r.data[0]!).toNat, (r.data[1]!).toNat, (r.data[2]!).toNat⟩
theorem near_iff {r : Slice UInt32} : near r ↔ Close (pv r) :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩, fun h k hk => by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact h.1
    · exact h.2.1
    · exact h.2.2⟩
section
variable {sp sp1 sp2 : blockSplit} {seqs s1 s2 : Slice seq} {first i : Int64} {c d cr dr c2 d2 : Slice UInt32} {v x y : UInt32} {b : Bool} {o : Slice (Slice UInt32)}
theorem lit_iff {a : UInt32} : decide (a = 0) = true ↔ a.toNat = 0 := by rw [decide_eq_true_eq, ← UInt32.toNat_inj]; rfl
/-- Sequence number `i`, before its turn. -/
theorem turn_of (F : followed seqs c) (S : settled seqs s1 i c d cr dr) (h0 : 0 ≤ i.toInt) (hi : i.toInt < s1.data.size) :
    s1.data[i.toInt.toNat]! = seqs.data[i.toInt.toNat]! ∧ 1 ≤ (s1.data[i.toInt.toNat]!).offset.toNat ∧ (s1.data[i.toInt.toNat]!).offset.toNat < 2 ^ 31 ∧
      (offset (s1.data[i.toInt.toNat]!).offset.toNat (s1.data[i.toInt.toNat]!).litLen.toNat (pv cr)).1 ≠ 0 := by
  obtain ⟨⟨lits, z, R⟩, sm⟩ := F
  obtain ⟨n, -, hc, -, -, same⟩ := S
  have e := same _ (Nat.le_refl _)
  have hk : i.toInt.toNat < seqs.data.size := by omega
  rw [e]
  have g : asNum seqs.data[i.toInt.toNat]! ∈ nums seqs := List.mem_map_of_mem (by rw [getElem!_pos seqs.data _ hk]; exact Array.getElem_mem_toList hk)
  have cut : nums seqs = nums ⟨seqs.data, seqs.size_lt⟩ := rfl
  have sp : seqs.data.toList = seqs.data.toList.take i.toInt.toNat ++ seqs.data[i.toInt.toNat]! :: seqs.data.toList.drop (i.toInt.toNat + 1) := by
    rw [getElem!_pos seqs.data _ hk, ← Array.getElem_toList hk, ← List.drop_eq_getElem_cons (by simpa using hk), List.take_append_drop]
  have R : resolve (seqs.data.toList.map asNum) (pv c) lits = some z := R
  rw [sp, List.map_append, List.map_cons] at R
  have q := resolve_some R
  have hc : pv cr = moves (pv c) ((seqs.data.toList.take i.toInt.toNat).map asNum) := hc
  exact ⟨rfl, (sm _ g).1, (sm _ g).2, by rw [hc]; exact q⟩
theorem far_again {P D : Prev} {q : Num} (h : ¬ q.off ≤ 3) : again P D q = q.off := by unfold again; dsimp only; rw [ite_eq_right fun x => h x.1]
/-- The two agree on what the number means. -/
theorem same_again (N : near cr) (z : v.toNat < 2 ^ 31) (n : (offset v.toNat (if b then 0 else 1) (pv cr)).1 ≠ 0) (A : meant cr v b x) (B : meant dr v b y) :
    (x = y → (offset v.toNat (if b then 0 else 1) (pv cr)).1 = (offset v.toNat (if b then 0 else 1) (pv dr)).1) ∧
      (¬ x = y → ¬ (offset v.toNat (if b then 0 else 1) (pv cr)).1 = (offset v.toNat (if b then 0 else 1) (pv dr)).1 ∧ (x + 3).toNat = (offset v.toNat (if b then 0 else 1) (pv cr)).1 + 3) := by
  have k := ((near_iff.1 N).offset (ll := if b then 0 else 1) z).1
  have A : x.toNat = (offset v.toNat (if b then 0 else 1) (pv cr)).1 ∨ (offset v.toNat (if b then 0 else 1) (pv cr)).1 = 0 ∧ x.toNat = 2 ^ 32 - 1 := A
  have B : y.toNat = (offset v.toNat (if b then 0 else 1) (pv dr)).1 ∨ (offset v.toNat (if b then 0 else 1) (pv dr)).1 = 0 ∧ y.toNat = 2 ^ 32 - 1 := B
  refine ⟨fun e => ?_, fun e => ⟨fun g => e ?_, ?_⟩⟩
  · subst e; omega
  · rw [← UInt32.toNat_inj]; omega
  · rw [UInt32.toNat_add]; show (_ + 3) % 2 ^ 32 = _; omega
/-- One turn of the loop: the sequence has the number `v` now. -/
theorem settled_step (S : settled seqs s1 i c d cr dr) (F : followed seqs c) (Nc : near cr) (Nd : near dr) (h0 : 0 ≤ i.toInt) (hi : i.toInt < s1.data.size) (hn : (i + 1).toInt = i.toInt + 1)
    (z : s2.data.size = s1.data.size) (g : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with offset := v } else s1.data[k]!)
    (hv : v.toNat = again (pv cr) (pv dr) (asNum s1.data[i.toInt.toNat]!))
    (hc : pushed cr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) c2) (hd : pushed dr v (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) d2) :
    near c2 ∧ near d2 ∧ settled seqs s2 (i + 1) c d c2 d2 := by
  obtain ⟨e, l1, l2, nz⟩ := turn_of F S h0 hi
  have ag := (near_iff.1 Nc).again (d := pv dr) (q := asNum s1.data[i.toInt.toNat]!) ⟨l1, l2⟩
  have as := again_same (c := pv cr) (d := pv dr) (q := asNum s1.data[i.toInt.toNat]!) nz
  obtain ⟨n, a1, a2, a3, a4, same⟩ := S
  have hc := hc.2; have hd := hd.2
  rw [offset_lits lit_iff] at hc hd
  have hc : pv c2 = _ := hc nz
  have hd : pv d2 = _ := hd (by rw [hv]; exact fun x => nz (as.symm.trans x))
  have hk : i.toInt.toNat < seqs.data.size := by omega
  have step := Settled.step (c2 := pv cr) (d2 := pv dr) (old := (seqs.data.toList.take i.toInt.toNat).map asNum) (new := (s1.data.toList.take i.toInt.toNat).map asNum) (c := pv c) (d := pv d) (q := asNum s1.data[i.toInt.toNat]!) ⟨a1, a2, a3, a4⟩ ag
  have o1 : (seqs.data.toList.take (i.toInt.toNat + 1)).map asNum = (seqs.data.toList.take i.toInt.toNat).map asNum ++ [asNum s1.data[i.toInt.toNat]!] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hk), List.map_append, e, getElem!_pos seqs.data _ hk]; rfl
  have t1 : s2.data.toList.take i.toInt.toNat = s1.data.toList.take i.toInt.toNat := by
    refine List.ext_getElem (by simp [z]) fun k k1 k2 => ?_
    simp only [List.length_take, Array.length_toList] at k1 k2
    have w := g k; rw [ite_eq_right (by omega), getElem!_pos s2.data k (by omega), getElem!_pos s1.data k (by omega)] at w
    simpa using w
  have hk2 : i.toInt.toNat < s2.data.size := by omega
  have o2 : (s2.data.toList.take (i.toInt.toNat + 1)).map asNum = (s1.data.toList.take i.toInt.toNat).map asNum ++ [{ asNum s1.data[i.toInt.toNat]! with off := again (pv cr) (pv dr) (asNum s1.data[i.toInt.toNat]!) }] := by
    have w := g i.toInt.toNat; rw [ite_eq_left rfl, getElem!_pos s2.data _ hk2] at w
    rw [List.take_succ_eq_append_getElem (by simpa using hk2), List.map_append, t1, Array.getElem_toList, w, ← hv]; rfl
  have nn : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
  have cc := ((near_iff.1 Nc).offset (ll := (s1.data[i.toInt.toNat]!).litLen.toNat) l2).2
  have dd := ((near_iff.1 Nd).offset (ll := (s1.data[i.toInt.toNat]!).litLen.toNat) (v := v.toNat) (by rw [hv]; exact ag.2)).2
  rw [← o1, ← o2] at step
  obtain ⟨b1, b2, b3, b4⟩ := step
  refine ⟨near_iff.2 (by rw [hc]; exact cc), near_iff.2 (by rw [hd]; exact dd), ?_⟩
  unfold settled; rw [nn]
  refine ⟨z.trans n, b1, hc.trans b2, ?_, b4, fun k h => ?_⟩
  · refine hd.trans ?_; rw [hv]; exact b3
  · rw [g k, ite_eq_right (by omega)]; exact same k (by omega)
/-- What an append leaves. -/
theorem more_list {α} [Inhabited α] {a b : Slice α} {w : α} (z : b.data.size = a.data.size + 1) (p : ∀ k : Nat, b.data[k]! = if k = a.data.size then w else a.data[k]!) : b.data.toList = a.data.toList ++ [w] := by
  refine List.ext_getElem (by simp [z]) fun k h1 h2 => ?_
  simp only [Array.length_toList] at h1
  have g := p k; rw [getElem!_pos b.data k h1] at g
  rw [Array.getElem_toList, g]
  split
  · next h => subst h; simp
  · next h => rw [getElem!_pos a.data k (by omega), List.getElem_append_left (by simp only [Array.length_toList]; omega), Array.getElem_toList]
theorem noted_same (N : noted sp sp1 seqs s1 first i) (S : settled seqs s1 i c d cr dr) (h0 : 0 ≤ i.toInt) (hn : (i + 1).toInt = i.toInt + 1) : noted sp sp1 seqs s1 first (i + 1) := by
  obtain ⟨t, a1, a2, a3, a4, a5⟩ := N
  have nn : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
  unfold noted; rw [nn]
  refine ⟨t, a1, a2, by omega, fun x h => ?_, fun k h => ?_⟩
  · obtain ⟨k, h1, h2⟩ := a4 x h; exact ⟨k, by omega, h2⟩
  · by_cases e : k = i.toInt.toNat
    · exact .inl (S.2.2.2.2.2 k (by omega))
    · exact a5 k (by omega)
theorem first_conv (h : 0 ≤ first.toInt ∧ first.toInt < 1048576) (h0 : 0 ≤ i.toInt ∧ i.toInt < 1048576) : (conv (first + i) : UInt32) = UInt32.ofNat (first.toInt.toNat + i.toInt.toNat) := by
  have e : (first + i).toInt = first.toInt + i.toInt := add_ok ⟨by omega, by omega, by omega, by omega⟩
  rw [← UInt32.toNat_inj, conv_count (by omega) (by omega), e, UInt32.toNat_ofNat']; omega
theorem noted_more (N : noted sp sp1 seqs s1 first i) (hi : i.toInt < s1.data.size) (S : settled seqs s1 i c d cr dr) (h0 : 0 ≤ i.toInt ∧ i.toInt < 1048576) (hf : 0 ≤ first.toInt ∧ first.toInt < 1048576) (hn : (i + 1).toInt = i.toInt + 1)
    (g : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with offset := v } else s1.data[k]!)
    {w : Slice UInt32} (hw : w.data.toList = [(conv (first + i) : UInt32), (s1.data[i.toInt.toNat]!).offset]) (z : o.data.size = sp1.offsets.data.size + 1) (p : ∀ k : Nat, o.data[k]! = if k = sp1.offsets.data.size then w else sp1.offsets.data[k]!) :
    noted sp { sp1 with offsets := o } seqs s2 first (i + 1) := by
  obtain ⟨t, a1, a2, a3, a4, a5⟩ := N
  have nn : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
  have e := S.2.2.2.2.2 _ (Nat.le_refl i.toInt.toNat)
  have p : o.data.toList = sp1.offsets.data.toList ++ [w] := more_list z p
  unfold noted; rw [nn]
  refine ⟨t ++ [w], ?_, ?_, by rw [List.length_append, List.length_singleton]; have := S.1; omega, fun x h => ?_, fun k h => ?_⟩
  · show o.data.toList = _; rw [p, a1, List.append_assoc]
  · rw [a2]
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨k, h1, h2⟩ := a4 x h; exact ⟨k, by omega, h2⟩
    · rw [List.mem_singleton.1 h]; exact ⟨_, ⟨Nat.lt_succ_self i.toInt.toNat, by have := S.1; omega⟩, by rw [hw, first_conv hf h0, e]⟩
  · by_cases q : k = i.toInt.toNat
    · subst q
      refine .inr ⟨by rw [g, ite_eq_left rfl, e], _, List.mem_append.2 (.inr (List.mem_singleton.2 rfl)), by rw [hw, first_conv hf h0, e]⟩
    · rw [g k, ite_eq_right q]
      rcases a5 k (by omega) with w | ⟨w, x, w1, w2⟩
      · exact .inl w
      · exact .inr ⟨w, x, List.mem_append.2 (.inl w1), w2⟩
attribute [local irreducible] near settled noted followed pushed meant
theorem settled_none (F : followed seqs c) : settled seqs seqs 0 c d c d := by
  unfold settled; exact ⟨rfl, rfl, rfl, rfl, fun _ h => (nomatch h), fun _ _ => rfl⟩
theorem noted_none : noted sp sp seqs seqs first 0 := by
  unfold noted; exact ⟨[], by simp, rfl, ⟨Nat.le_refl _, Nat.zero_le _⟩, fun _ h => (nomatch h), fun k h => absurd h (Nat.not_lt_zero k)⟩
theorem settled_all (S : settled seqs s1 i c d cr dr) (h : (seqs.data.size : Int) ≤ i.toInt) (z : (seqs.data.size : Int) < 1048576) : settled seqs s1 1099511627776 c d cr dr := by
  unfold settled at *
  have e : Int64.toInt 1099511627776 = 1099511627776 := rfl
  have t : ∀ a : Slice seq, a.data.size = seqs.data.size → a.data.toList.take (Int64.toInt 1099511627776).toNat = a.data.toList.take i.toInt.toNat := fun a q => by
    rw [List.take_of_length_le (by simp only [Array.length_toList]; omega), List.take_of_length_le (by simp only [Array.length_toList]; omega)]
  rw [t s1 S.1, t seqs rfl]
  exact ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, fun k h => by
    rw [getElem!_neg _ k (by have := S.1; omega), getElem!_neg _ k (by omega)]⟩
theorem noted_all (N : noted sp sp1 seqs s1 first i) (h : (seqs.data.size : Int) ≤ i.toInt) (z : (i.toInt : Int) < 1048576) (e : s1.data.size = seqs.data.size) : noted sp sp1 seqs s1 first 1099511627776 := by
  unfold noted at *
  have q : Int64.toInt 1099511627776 = 1099511627776 := rfl
  obtain ⟨t, a1, a2, a3, a4, a5⟩ := N
  refine ⟨t, a1, a2, by omega, fun x h => ?_, fun k _ => ?_⟩
  · obtain ⟨k, h1, h2⟩ := a4 x h; exact ⟨k, by omega, h2⟩
  · by_cases g : k < i.toInt.toNat
    · exact a5 k g
    · exact .inl (by rw [getElem!_neg _ k (by omega), getElem!_neg _ k (by omega)])
theorem noted_room (N : noted sp sp1 seqs s1 first i) (h : (sp.offsets.data.size : Int) < 1048576) (z : i.toInt < 1048576) : sp1.offsets.data.size + 1 < 9223372036854775808 := by
  unfold noted at N; obtain ⟨t, a1, -, a3, -⟩ := N
  have := congrArg List.length a1; simp only [List.length_append, Array.length_toList] at this; omega
theorem same_seq (g : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with offset := v } else s1.data[k]!) : (s2.data[i.toInt.toNat]!).offset = v ∧ (s2.data[i.toInt.toNat]!).litLen = (s1.data[i.toInt.toNat]!).litLen := by
  rw [g, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
theorem kept_seq {k : Nat} : s1.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with offset := (s1.data[i.toInt.toNat]!).offset } else s1.data[k]! := by
  split
  · next h => rw [h]
  · rfl
/-- The three ways through the loop. -/
def Turned (seqs s2 : Slice seq) (i : Int64) (c d c2 d2 : Slice UInt32) : Prop := (c2.data.size : Int) = 3 ∧ (d2.data.size : Int) = 3 ∧ near c2 ∧ near d2 ∧ settled seqs s2 (i + 1) c d c2 d2
theorem pushed_size (h : pushed cr v b c2) : (c2.data.size : Int) = 3 := by unfold pushed at h; exact congrArg _ h.1
theorem step_far (S : settled seqs s1 i c d cr dr) (F : followed seqs c) (Nc : near cr) (Nd : near dr) (h0 : 0 ≤ i.toInt) (hi : i.toInt < s1.data.size) (hn : (i + 1).toInt = i.toInt + 1) (f : ¬ (s1.data[i.toInt.toNat]!).offset ≤ 3)
    (hc : pushed cr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) c2) (hd : pushed dr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) d2) : Turned seqs s1 i c d c2 d2 :=
  ⟨pushed_size hc, pushed_size hd, settled_step S F Nc Nd h0 hi hn rfl (fun _ => kept_seq) (far_again (q := asNum s1.data[i.toInt.toNat]!) fun x => f (UInt32.le_iff_toNat_le.2 x)).symm hc hd⟩
theorem step_same (S : settled seqs s1 i c d cr dr) (F : followed seqs c) (Nc : near cr) (Nd : near dr) (h0 : 0 ≤ i.toInt) (hi : i.toInt < s1.data.size) (hn : (i + 1).toInt = i.toInt + 1)
    (A : meant cr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) x) (B : meant dr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) y) (e : x = y)
    (hc : pushed cr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) c2) (hd : pushed dr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) d2) : Turned seqs s1 i c d c2 d2 := by
  obtain ⟨-, l1, l2, nz⟩ := turn_of F S h0 hi
  have q := (same_again Nc l2 (by rw [offset_lits lit_iff]; exact nz) A B).1 e
  rw [offset_lits lit_iff, offset_lits lit_iff] at q
  refine ⟨pushed_size hc, pushed_size hd, settled_step S F Nc Nd h0 hi hn rfl (fun _ => kept_seq) ?_ hc hd⟩
  unfold again; dsimp only; rw [ite_eq_right fun h => h.2 q]
theorem step_new (S : settled seqs s1 i c d cr dr) (F : followed seqs c) (Nc : near cr) (Nd : near dr) (h0 : 0 ≤ i.toInt) (hi : i.toInt < s1.data.size) (hn : (i + 1).toInt = i.toInt + 1) (f : (s1.data[i.toInt.toNat]!).offset ≤ 3)
    (A : meant cr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) x) (B : meant dr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) y) (e : ¬ x = y)
    (z : s2.data.size = s1.data.size) (g : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with offset := x + 3 } else s1.data[k]!)
    (hc : pushed cr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) c2) (hd : pushed dr (s2.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) d2) : Turned seqs s2 i c d c2 d2 := by
  obtain ⟨-, l1, l2, nz⟩ := turn_of F S h0 hi
  have q := (same_again Nc l2 (by rw [offset_lits lit_iff]; exact nz) A B).2 e
  rw [offset_lits lit_iff, offset_lits lit_iff] at q
  rw [(same_seq g).1] at hd
  refine ⟨pushed_size hc, pushed_size hd, settled_step S F Nc Nd h0 hi hn z g ?_ hc hd⟩
  unfold again; dsimp only; rw [ite_eq_left ⟨UInt32.le_iff_toNat_le.1 f, q.1⟩]; exact q.2
/-- The new number is one. -/
theorem new_pos (S : settled seqs s1 i c d cr dr) (F : followed seqs c) (Nc : near cr) (h0 : 0 ≤ i.toInt) (hi : i.toInt < s1.data.size)
    (A : meant cr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) x) (B : meant dr (s1.data[i.toInt.toNat]!).offset (decide ((s1.data[i.toInt.toNat]!).litLen = 0)) y) (e : ¬ x = y)
    (g : ∀ k : Nat, s2.data[k]! = if k = i.toInt.toNat then { s1.data[i.toInt.toNat]! with offset := x + 3 } else s1.data[k]!) : 1 ≤ ((s2.data[i.toInt.toNat]!).offset.toNat : Int) := by
  obtain ⟨-, l1, l2, nz⟩ := turn_of F S h0 hi
  have q := (same_again Nc l2 (by rw [offset_lits lit_iff]; exact nz) A B).2 e
  rw [(same_seq g).1]; omega
end
theorem blockSplit.resolveReps.correct : blockSplit.resolveReps.spec := by
  intro sp seqs first c d
  rcases sp with _ | sp
  · exact of_false (by simp)
  vcgen [blockSplit.resolveReps]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals have z0 : Int64.toInt 0 = 0 := rfl
  all_goals have sl := len_int seqs
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals try (have ge : ¬ i.toInt < seqs.len.toInt := fun h => (a! : ¬ i < seqs.len) (Int64.lt_iff_toInt_lt.2 h))
  all_goals try (
    have lt := Int64.lt_iff_toInt_lt.1 (a! : i < seqs.len)
    have nx : (i + 1).toInt = i.toInt + 1 := add_ok ⟨by omega, by omega, by decide, by decide⟩
    obtain ⟨t1, t2, t3, t4⟩ := turn_of a! a! a! (by omega))
  all_goals try (have T := step_far a! a! a! a! a! (by omega) nx a! a! a!)
  all_goals try (have T := step_same a! a! a! a! a! (by omega) nx a! a! a! a! a!)
  all_goals try (have T := step_new a! a! a! a! a! (by omega) nx a! a! a! a! a! a! a! a!)
  all_goals first
    | with_reducible assumption
    | omega
    | exact Int.ofNat_le.2 (UInt32.le_iff_toNat_le.1 a!)
    | exact T.1 | exact T.2.1 | exact T.2.2.1 | exact T.2.2.2.1 | exact T.2.2.2.2
    | exact new_pos a! a! a! a! (by omega) a! a! a! a!
    | exact settled_none a!
    | exact noted_none
    | exact settled_all a! (by omega) a!
    | exact noted_all a! (by omega) (by omega) (by omega)
    | exact noted_room a! a! (by omega)
    | exact noted_same a! a! a! nx
    | exact noted_more a! (by omega) a! ⟨a!, by omega⟩ ⟨a!, a!⟩ nx a! rfl a! a!
go_spec blockSplit.resolveReps.correct
end encgo
