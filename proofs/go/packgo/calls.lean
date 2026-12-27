import packgo.small
import treego.tree
import streamgo.four
import fencgo.main
import fencgo.header
import TCB.Call.Pack
/-! The contracts of the calls that huff0's `Compress1X` and `Compress4X` make, from what is proved of the functions that they call. Each of these is proved in a package of its own, whose
`Scratch` has only the fields that the function uses. So it can't change the others. -/
open Go2Lean Std.WP Zstd.Written
namespace packgo
/-! `run` is what a call does, and `IsCallOf g` says that `g` does that. -/
theorem calls_possible : CallsPossible := by
  unfold CallsPossible
  let z : Slice UInt8 := ⟨Array.replicate 256 0, by rw [Array.size_replicate]; decide⟩
  refine ⟨⟨fun s x => Scratch.buildCTableLog.run default (s.getD default), fun s x => ⟨default, rfl⟩⟩, ⟨fun s x => Scratch.write.run z {} (s.getD default), fun s x => ⟨z, {}, Array.size_replicate, ?_, ?_, rfl⟩⟩,
    ⟨fun s x four => Scratch.compressor.run (s.getD default) x four, fun s x four => rfl⟩⟩
  · show (List.replicate 256 (0 : UInt32)).toArray.size = 256; rw [List.size_toArray, List.length_replicate]
  · show (List.replicate 256 (0 : Int16)).toArray.size = 256; rw [List.size_toArray, List.length_replicate]

variable {α β γ : Type}
theorem each_list {f : α → β} {s : Slice α} : (each f s).data.toList = s.data.toList.map f := by unfold each; simp
theorem each_back {f : α → β} {g : β → α} {s : Slice α} (h : ∀ x, g (f x) = x) : each g (each f s) = s := by
  rcases s with ⟨⟨l⟩, hl⟩; unfold each; congr; simp [Function.comp_def, h]
theorem each_size {f : α → β} {s : Slice α} : (each f s).data.size = s.data.size := by unfold each; simp
theorem name_none {p : String} {e : Option Err} : name p e = none ↔ e = none := by
  unfold name; split
  · next h => refine ⟨nofun, fun z => ?_⟩; subst z; cases h
  · rfl
theorem name_inc {p : String} {e : Option Err} (h : Err.isSentinel e ("github.com/klauspost/compress/proofs/go/" ++ p) = true) :
    Err.isSentinel (name p e) "github.com/klauspost/compress/proofs/go/packgo.ErrIncompressible" = true := by unfold name; rw [ite_eq_left h]; decide
variable {s : Scratch} {x : Slice UInt8}
theorem asked_of {n : Slice UInt64} (T : two s x) (E : enough s s.actualTableLog) (l1 : 1 ≤ s.actualTableLog.toNat) (l2 : s.actualTableLog.toNat ≤ 11) :
    treego.asked ⟨s.count, s.symbolLen, s.actualTableLog, each (fun c => ⟨c.val, c.nBits⟩) s.cTable, n⟩ := by
  have T : (view s).Two (B x) := T
  have c : ∀ k, k < 256 → (view s).counts.getD k 0 = hist s.count k := fun k h => c_at (by rw [← c_len]; exact T.tally.1.symm ▸ h)
  have n := T.last
  have e {k} (h : k < s.symbolLen.toNat) := (c k (Nat.lt_of_lt_of_le h n.2.1)).symm
  refine ⟨c_len.symm.trans T.tally.1, ?_, n.2.1, ?_, ?_, ?_, l1, l2, ?_⟩
  · obtain ⟨i, h, -⟩ := T.two; have h : i < s.symbolLen.toNat - 1 := h; show 2 ≤ s.symbolLen.toNat; omega
  · have := n.1; have h : 1 ≤ s.symbolLen.toNat := this; rw [e (by show s.symbolLen.toNat - 1 < _; omega)]; exact n.2.2.1
  · obtain ⟨i, h, z⟩ := T.two; have h : i < s.symbolLen.toNat - 1 := h; exact ⟨i, h, by rw [e (by omega)]; exact z⟩
  · have a := T.tally.sum n below; have b := T.src.2
    show upto (hist s.count) s.symbolLen.toNat ≤ _
    rw [upto_congr fun j h => e h]; have a : upto (fun k => (view s).counts.getD k 0) s.symbolLen.toNat = _ := a; omega
  · have E := E.2
    show upto (fun j => if hist s.count j = 0 then 0 else 1) s.symbolLen.toNat ≤ _
    rw [upto_congr fun j h => show _ = (fun j => if (view s).counts.getD j 0 = 0 then 0 else 1) j by dsimp only; rw [e h]]; exact E
theorem Scratch.buildCTableLog.contract (h : IsCall) : spec := by
  refine fun s x => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨hs, T⟩, E⟩, l1⟩, l2⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  obtain ⟨n, c⟩ := h s x
  have T : two s x := T
  unfold run at c
  obtain ⟨⟨e, t⟩, r, ⟨⟨rfl, ht⟩, k⟩, d⟩ := GoM.ok_of_triple (treego.Scratch.buildCTableLog.correct _) ⟨Option.some_ne_none _, asked_of (n := n) T E (Int.ofNat_le.1 l1) (Int.ofNat_le.1 l2)⟩
  rcases t with _ | t; · exact absurd rfl ht
  rw [r] at c
  refine ⟨_, c, ⟨⟨rfl, Option.some_ne_none _⟩, ?_⟩, Int.ofNat_le.2 k.2.2⟩
  have t1 : t.count = s.count := k.1
  have t2 : t.symbolLen = s.symbolLen := k.2.1
  have t3 : t.actualTableLog.toNat ≤ s.actualTableLog.toNat := k.2.2
  have n1 : ((each (fun c => ⟨c.val, c.nBits⟩) t.cTable : Slice cTableEntry).data.toList.map (·.nBits.toNat)) = t.cTable.data.toList.map (·.nBits.toNat) := by rw [each_list, List.map_map]; rfl
  have n2 : ((each (fun c => ⟨c.val, c.nBits⟩) t.cTable : Slice cTableEntry).data.toList.map (·.val.toNat)) = t.cTable.data.toList.map (·.val.toNat) := by rw [each_list, List.map_map]; rfl
  have d : Chosen ((List.range t.symbolLen.toNat).map (hist t.count)) (t.cTable.data.toList.map (·.nBits.toNat)) (t.cTable.data.toList.map (·.val.toNat)) t.actualTableLog.toNat := d
  rw [t1, t2] at d
  have T' : (view s).Two (B x) := T
  have z : (t.cTable.data.toList.map (·.nBits.toNat)).length = s.symbolLen.toNat := d.size.trans (by simp)
  have ln : ((List.range s.symbolLen.toNat).map (hist s.count)).length = s.symbolLen.toNat := by simp
  have ge {j} (h : j < s.symbolLen.toNat) : ((List.range s.symbolLen.toNat).map (hist s.count)).getD j 0 = (view s).counts.getD j 0 := by
    rw [c_at (by rw [← c_len]; exact T'.tally.1.symm ▸ Nat.lt_of_lt_of_le h T'.last.2.1)]; simp [List.getD_eq_getElem?_getD, h, hist]
  let e : Scratch := { s with count := t.count, symbolLen := t.symbolLen, actualTableLog := t.actualTableLog, cTable := each (fun c => ⟨c.val, c.nBits⟩) t.cTable }
  replace n1 : (view e).cur.lens = _ := n1
  replace n2 : (view e).cur.vals = _ := n2
  show (view s).Built (view e) (B x)
  refine ⟨by simp only [e, view, t1, t2], ?_, ?_, ?_, ?_⟩
  · show Code _ _ t.actualTableLog.toNat
    rw [n1, n2]; exact ⟨d.complete, fun j h => d.code j (by rw [ln, ← z]; exact h)⟩
  · exact Nat.le_trans t3 (Int.ofNat_le.1 l2)
  · rw [n1]
    refine known_of T'.tally (fun j h q => ?_) below
    have j' : j < s.symbolLen.toNat := Nat.lt_of_not_le fun g => q (T'.last.2.2.2 j g)
    exact ⟨z.symm ▸ j', fun g => q (by rw [← ge j']; exact (d.used j (ln.symm ▸ j')).1 g)⟩
  · rw [n1]; exact z
theorem others_of {p q : fencgo.huffScratch} (h : fencgo.others p q) : q.count = p.count ∧ q.symbolLen = p.symbolLen ∧ q.actualTableLog = p.actualTableLog ∧ q.prevTableLog = p.prevTableLog ∧
    q.prevTable = p.prevTable ∧ q.cTable = p.cTable := h
theorem header_small {dst new lens : List Nat} {L : Nat} (h : Appended dst new lens L) : new.length ≤ dst.length + 129 := by
  obtain ⟨hdr, rfl, h⟩ := h
  rw [List.length_append]
  cases h with
  | direct _ h _ => rw [List.length_cons, pairs_length]; omega
  | fse h => rw [List.length_cons]; omega
theorem Scratch.write.contract (h : IsCall) : spec := by
  refine fun s x => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨hs, T⟩, K⟩, Z⟩, z⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  obtain ⟨w, f, w1, w2, w3, c⟩ := h s x
  have n := two.nums T
  have K : Code (view s).cur.lens (view s).cur.vals (view s).cur.L ∧ (view s).cur.L ≤ 11 ∧ Known (view s).cur.lens (B x) := K
  have Z : s.cTable.data.size = s.symbolLen.toNat := Z
  have z : s.Out.data.size = 0 := Int.ofNat_inj.1 z
  unfold run at c
  let c' : Slice fencgo.huffEntry := each (fun c => ⟨c.val, c.nBits⟩) s.cTable
  have n1 : c'.data.toList.map (·.nBits.toNat) = (view s).cur.lens := by simp only [c', each_list, List.map_map]; rfl
  have l1 : c'.data.size = s.symbolLen.toNat := each_size.trans Z
  have two : 2 ≤ s.symbolLen.toNat := n.2.2.2.1
  have big : s.symbolLen.toNat ≤ 256 := n.2.2.2.2.1
  have ft : fencgo.fits c' s.actualTableLog s.symbolLen := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := K.1.complete
    have low : ∀ k : Nat, k < s.symbolLen.toNat → (c'.data[k]!).nBits.toNat ≤ s.actualTableLog.toNat := fun k h => by
      refine a3 _ ?_
      rw [← n1]; exact List.mem_map.2 ⟨_, by simp [l1, h], rfl⟩
    refine ⟨?_, K.2.1, two, big, Nat.le_of_eq l1.symm, low⟩
    have : (view s).cur.lens.getLast?.getD 0 ≤ (view s).cur.L := by
      cases e : (view s).cur.lens.getLast? with
      | none => exact Nat.zero_le _
      | some v => exact a3 _ (List.mem_of_getLast? e)
    exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero a5) this
  obtain ⟨⟨o, e, t⟩, r, ⟨⟨⟨⟨ht, -⟩, k⟩, -⟩, -⟩, good, bad⟩ := GoM.ok_of_triple (fencgo.huffTable.appendHeader'.of fencgo.Compress.correct c' s.Out (some ⟨s.count, s.symbolLen, s.actualTableLog, s.prevTableLog, each (fun c => ⟨c.val, c.nBits⟩) s.prevTable, c', some f, w⟩) s.actualTableLog s.symbolLen)
    ⟨⟨⟨Option.some_ne_none _, w1, f, rfl, w2, w3⟩, ft⟩, by show (s.Out.data.size : Int) < _; rw [z]; decide⟩
  rcases t with _ | t; · exact absurd rfl ht
  simp only [c'] at r
  simp only [r] at c
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := others_of k
  simp only [Option.getD_some] at k1 k2 k3 k4 k5 k6
  have eq : s.after t o = { s with Out := o } := by
    unfold Scratch.after; rw [k1, k2, k3, k4, k5, k6]; simp only [c']; rw [each_back fun _ => rfl, each_back fun _ => rfl]
  refine ⟨_, c, ⟨⟨Option.some_ne_none _, ?_⟩, fun q => ?_⟩, ?_⟩
  · show wrote s (s.after t o)
    rw [eq]; rfl
  · have g : Appended (B s.Out) (B o) ((c'.data.toList.map (·.nBits.toNat)).take s.symbolLen.toNat) s.actualTableLog.toNat := good (name_none.1 q)
    rw [n1, List.take_of_length_le (Nat.le_of_eq ((List.length_map _).trans (Array.length_toList.trans Z)))] at g
    have e0 : B s.Out = [] := List.length_eq_zero_iff.1 (B_len.trans z)
    rw [e0] at g
    refine ⟨?_, ?_⟩
    · show headed (s.after t o)
      rw [eq]; exact g
    · have := header_small g
      rw [B_len, List.length_nil, Nat.zero_add] at this
      exact Int.ofNat_le.2 (show o.data.size ≤ 129 from this)
  · cases e with
    | none => exact .inl (name_none.2 rfl)
    | some e => exact .inr (name_inc (bad (Option.some_ne_none _)).2)
theorem Scratch.compressor.contract (h : IsCall) : spec := by
  refine fun s x four => Go2Lean.Std.triple_of fun ⟨⟨⟨hs, K⟩, l⟩, z⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  have c := h s x four
  unfold run at c
  have K : Code (view s).cur.lens (view s).cur.vals (view s).cur.L ∧ (view s).cur.L ≤ 11 ∧ Known (view s).cur.lens (B x) := K
  let t : streamgo.Scratch := ⟨s.actualTableLog, each (fun c => ⟨c.val, c.nBits⟩) s.cTable, s.Out⟩
  have n1 : t.cTable.data.toList.map (·.nBits.toNat) = (view s).cur.lens := by simp only [t, each_list, List.map_map]; rfl
  have n2 : t.cTable.data.toList.map (·.val.toNat) = (view s).cur.vals := by simp only [t, each_list, List.map_map]; rfl
  have co : streamgo.coded t := by show Code (List.map _ _) (List.map _ _) _; rw [n1, n2]; exact K.1
  have kn : streamgo.known t x := by show Known (List.map _ _) _; rw [n1]; exact K.2.2
  have l : (x.data.size : Int) ≤ 262143 := l
  have z : (s.Out.data.size : Int) ≤ 129 := z
  cases four with
  | true =>
    obtain ⟨⟨o, e, u⟩, r, ⟨⟨⟨hu, k⟩, -⟩, er⟩, good⟩ := GoM.ok_of_triple (streamgo.Scratch.compress4X.correct (some t) x)
      ⟨⟨⟨⟨⟨Option.some_ne_none _, co⟩, Int.ofNat_le.2 K.2.1⟩, kn⟩, by show (x.data.size : Int) < _; omega⟩, by show (s.Out.data.size : Int) < _; omega⟩
    rcases u with _ | u; · exact absurd rfl hu
    simp only [t] at r
    simp only [r, ite_true] at c
    have k1 : u.cTable = t.cTable := k.1
    have k2 : u.actualTableLog = t.actualTableLog := k.2
    have eq : ({ s with actualTableLog := u.actualTableLog, cTable := each (fun c => ⟨c.val, c.nBits⟩) u.cTable, Out := u.Out } : Scratch) = { s with Out := u.Out } := by
      rw [k1, k2]; simp only [t]; rw [each_back fun _ => rfl]
    refine ⟨_, c, ⟨⟨Option.some_ne_none _, ?_⟩, ?_⟩, fun q => ?_⟩
    · show wrote s ({ s with actualTableLog := u.actualTableLog, cTable := each (fun c => ⟨c.val, c.nBits⟩) u.cTable, Out := u.Out } : Scratch)
      rw [eq]; rfl
    · exact er.imp name_none.2 name_inc
    · show streams true ({ s with actualTableLog := u.actualTableLog, cTable := each (fun c => ⟨c.val, c.nBits⟩) u.cTable, Out := u.Out } : Scratch) _ _ _
      rw [eq]
      have g : Streamed4 (B s.Out) (B o) (B x) (u.cTable.data.toList.map (·.nBits.toNat)) u.actualTableLog.toNat := (good (name_none.1 q)).2
      rw [k1, k2, n1] at g; exact g
  | false =>
    obtain ⟨o, r, ⟨-, g⟩, -⟩ := GoM.ok_of_triple (streamgo.Scratch.compress1xDo.correct (some t) s.Out x)
      ⟨⟨⟨⟨⟨Option.some_ne_none _, co⟩, Int.ofNat_le.2 K.2.1⟩, kn⟩, by show (x.data.size : Int) < _; omega⟩, by show (s.Out.data.size : Int) < _; omega⟩
    simp only [t] at r
    simp only [r] at c
    refine ⟨_, c, ⟨⟨Option.some_ne_none _, rfl⟩, .inl rfl⟩, fun _ => ?_⟩
    have g : Streamed (B s.Out) (B o) (B x) (t.cTable.data.toList.map (·.nBits.toNat)) s.actualTableLog.toNat := g
    rw [n1] at g; exact g
end packgo
