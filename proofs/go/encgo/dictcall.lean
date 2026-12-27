import TCB.Call.Dict
import huffgo.readtable
import encgo.huff0
import zstdgo.main
import zstdgo.join
import zstdgo.tables
import Bridge.Tac
/-! The contracts of `loadDict`'s calls, from what is proved in `huffgo` and `zstdgo`. -/
open Go2Lean Std.WP Zstd.Written Bridge
namespace encgo
theorem read_lens {t : huffgo.Scratch} : (huff0Scratch.read t).prevTable.data.toList.map (·.nBits.toNat) = t.prevTable.data.toList.map (·.nBits.toNat) := by
  simp only [huff0Scratch.read, each_list, List.map_map, Function.comp_def]
theorem read_vals {t : huffgo.Scratch} : (huff0Scratch.read t).prevTable.data.toList.map (·.val.toNat) = t.prevTable.data.toList.map (·.val.toNat) := by
  simp only [huff0Scratch.read, each_list, List.map_map, Function.comp_def]
theorem new_counts : (({} : huff0Scratch).count.data.toList.map (·.toNat)) = List.replicate 256 0 := by
  show ((List.replicate 256 (0 : UInt32)).toArray.toList.map (·.toNat)) = _
  rw [List.toList_toArray, List.map_replicate]; rfl
theorem read_ready {t : huffgo.Scratch} (h : huffgo.coded t) (m : huffgo.made t) : huffReady (.read t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, W, -⟩ := m
  refine ⟨⟨⟨.inr ⟨?_, ?_⟩, ?_, rfl, .inr ?_⟩, ?_⟩, .inr ⟨?_, ?_⟩⟩
  · show Code ((huff0Scratch.read t).prevTable.data.toList.map (·.nBits.toNat)) ((huff0Scratch.read t).prevTable.data.toList.map (·.val.toNat)) t.prevTableLog.toNat
    rw [read_lens, read_vals]; exact h4
  · show t.prevTableLog.toNat ≤ 11
    rw [h1]; exact W.log.2
  · intro (z : t.canRestore = true); rw [h2] at z; cases z
  · show ∀ c ∈ (({} : huff0Scratch).count.data.toList.map (·.toNat)), c = 0
    rw [new_counts]; exact fun c h => (List.mem_replicate.1 h).2
  · show (({} : huff0Scratch).count.data.toList.map (·.toNat)).length = 256
    rw [new_counts, List.length_replicate]
  · show 5 ≤ (11 : UInt8).toNat; decide
  · show (11 : UInt8).toNat ≤ 11; decide
theorem read_tabled {x r : Slice UInt8} {t : huffgo.Scratch} (h : huffgo.coded t) (m : huffgo.made t) (k : huffgo.taken x t r) : tabled x (.read t) r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, W, -⟩ := m
  exact ⟨_, t.actualTableLog.toNat, k, W, read_lens.trans h3, congrArg UInt8.toNat h1⟩
theorem new_weights : ((({} : huffgo.Scratch).huffWeight.size : Nat) : Int) = 256 := by
  show (((List.replicate 256 (0 : UInt8)).toArray.size : Nat) : Int) = 256
  rw [List.size_toArray, List.length_replicate]; rfl
theorem huff0ReadTable.contract (h : IsCall) : spec := by
  refine fun x s => Go2Lean.Std.triple_of fun ⟨hs, n⟩ => ?_
  subst hs
  obtain ⟨⟨r, e, t⟩, q, a, -, -⟩ := GoM.ok_of_triple (huffgo.ReadTable.correct x (some {})) ⟨⟨Option.some_ne_none _, new_weights⟩, n⟩
  obtain ⟨e', i, c⟩ := h x r e t q
  refine ⟨_, c, fun z => ?_⟩
  obtain ⟨⟨⟨t0, m⟩, k⟩, l⟩ := a (i.1 z)
  rcases t with _ | t; · exact absurd rfl t0
  exact ⟨⟨Option.some_ne_none _, read_ready k m⟩, read_tabled k m l⟩
end encgo
namespace zstdgo
set_option experimental.vcgen true
/-- What `readAndBuild` read is still there when it has built the table. -/
theorem fseDecoder.readAndBuild.probs (s : Option fseDecoder) (b : Option byteReader) (t : tableIndex) (ext : Option symbolExt)
    (h : ((s ≠ none ∧ ((s.getD default).norm.size : Int) = 256) ∧ ((s.getD default).dt.size : Int) = 512) ∧ ((((b ≠ none) ∧ (0 ≤ ((b.getD default).off.toInt))) ∧ (((b.getD default).off.toInt) ≤ (((b.getD default).b).size : Int))) ∧ ((((b.getD default).b).size : Int) < 4611686018427387904)) ∧ ((t.toNat : Int) ≤ 2))
    (h' : ext ≠ none ∧ full (ext.getD default)) :
    ⦃ True ⦄ fseDecoder.readAndBuild s b t ext ⦃ fun (result, s', _) => result = none → ∃ d : fseDecoder, valid d.norm d.symbolLen d.actualTableLog ∧ known t d.symbolLen ∧ allowed t d.actualTableLog ∧ kept d (s'.getD default) ⦄ := by
  vcgen [fseDecoder.readAndBuild]
  all_goals first
    | (simp_all; done)
    | (rename_i e d _ H z _ _ K y
       have z : e = none := by cases e <;> simp_all
       exact ⟨d.getD default, H.2.1 z, (H.2.2.1 z).2, (H.2.2.2.1 z).2, (K.2.2 y).1.2⟩)
    | skip
/-- A table takes a byte at least. -/
theorem read_some {p : Slice UInt8} {d : fseDecoder} {o : Int64} (h : read p 0 d o) (hp : 0 < p.data.size) (h0 : 0 ≤ o.toInt) : 0 < o.toInt := by
  rcases Int.lt_or_eq_of_le h0 with h1 | h1
  · exact h1
  have h := h.2
  rw [← h1] at h
  obtain ⟨-, bs, -, -, u⟩ := h (by show _ < (List.drop 0 _).length; rw [List.drop_zero, List.length_map, Array.length_toList]; exact hp)
  exact absurd u (by show ¬ 0 = _; omega)
theorem is_err {e : Option Err} (h : e.isSome = true) : ¬ e = none := by rintro rfl; cases h
theorem late {e : Option Err} {p : Slice UInt8} {x : Option fseDecoder} {y : Option byteReader} {P Q : Prop} (h1 : ¬ e.isSome = true) (h2 : ¬ 0 < (y.getD default).off) (h3 : e = none → read p 0 (x.getD default) (y.getD default).off)
    (h4 : e = none → ((¬ y = none ∧ 0 ≤ (y.getD default).off.toInt) ∧ P) ∧ Q) (hp : (p.data.size : Int) = 4) : False := by
  have z : e = none := by cases e <;> simp_all
  exact h2 (Int64.lt_iff_toInt_lt.2 (read_some (h3 z) (by omega) (h4 z).1.1.2))
set_option maxRecDepth 8000 in
/-- Behind the last byte there is no table: `readNCount` reads a copy that is padded with zeros, and that needs the padding. -/
theorem ended (s : fseDecoder) (b : byteReader) (t : tableIndex) (e : b.off = b.b.len) (hs : ((s.norm.size : Nat) : Int) = 256) (hd : ((s.dt.size : Nat) : Int) = 512) (ht : (t.toNat : Int) ≤ 2) (hb : (b.b.size : Int) < 4611686018427387904) :
    ⦃ True ⦄ fseDecoder.readNCount (some s) (some b) t ⦃ fun x => x.1 ≠ none ⦄ := by
  have e' : b.off.toInt = b.b.data.size := by rw [e, Slice.toInt_len]
  have k0 : Int64.toInt 0 = 0 := rfl
  have l4 : (Slice.ofList (List.replicate 4 (0 : UInt8)) (by decide)).len.toInt = 4 := rfl
  have s4 : (Slice.ofList (List.replicate 4 (0 : UInt8)) (by decide)).data.size = 4 := rfl
  have lb : b.b.len.toInt = b.b.data.size := Slice.toInt_len _
  have r : byteReader.remain b = pure 0 := by unfold byteReader.remain; rw [e, Int64.sub_self]
  have g : (Ptr.get (some b) : GoM byteReader) = pure b := rfl
  rw [fseDecoder.readNCount]; dsimp only; rw [g, pure_bind, r, pure_bind, ite_eq_left (by decide)]
  vcgen
  all_goals z_ands
  all_goals (try dsimp only [Option.getD_some] at *)
  all_goals (try simp only [Go2Lean.natCast_eq_cast, Slice.toInt_len, Slice.size_eq] at *)
  all_goals first
    | with_reducible assumption
    | omega
    | exact Option.some_ne_none _
    | exact is_err a!
    | exact (late a! a! a! a! (by omega)).elim
    | skip
theorem ended' (s : fseDecoder) (b : byteReader) (t : tableIndex) (x : Option symbolExt) (e : b.off = b.b.len) (hs : ((s.norm.size : Nat) : Int) = 256) (hd : ((s.dt.size : Nat) : Int) = 512) (ht : (t.toNat : Int) ≤ 2) (hb : (b.b.size : Int) < 4611686018427387904) :
    ⦃ True ⦄ fseDecoder.readAndBuild (some s) (some b) t x ⦃ fun x => x.1 ≠ none ⦄ := by
  have E := ended s b t e hs hd ht hb
  obtain ⟨⟨r, a, c⟩, h, n⟩ := GoM.ok_of_triple E trivial
  refine Go2Lean.Std.triple_of fun _ => ⟨(r, a, c), ?_, n⟩
  unfold fseDecoder.readAndBuild
  dsimp only
  rw [h]
  cases r with
  | none => exact absurd rfl n
  | some r => rfl
theorem read_on {b : Slice UInt8} {i j : Int64} {d : fseDecoder} (h : read b i d j) (hi : 0 ≤ i.toInt) (hj : 0 ≤ j.toInt) (h' : i.toInt < b.data.size) : i.toInt ≤ j.toInt := by
  refine Int.not_lt.1 fun l => ?_
  have h := h.2
  rw [show j.toInt.toNat - i.toInt.toNat = 0 by omega] at h
  obtain ⟨-, bs, -, -, u⟩ := h (by rw [List.length_drop, List.length_map, Array.length_toList]; omega)
  omega
end zstdgo
namespace encgo
theorem dict_possible : DictPossible := by
  refine ⟨⟨fun x _ => match huffgo.ReadTable x (some {}) with
    | .ok (r, e, t) => .ok (t.map .read, r, e)
    | _ => default, fun x r e t h => ⟨e, Iff.rfl, by simp only [h]⟩⟩, ?_⟩
  have X : ∀ t : tableIndex, ∃ x, t.toNat ≤ 2 → ∃ m, zstdgo.meanings t = .ok (m, x) := fun t => by
    by_cases h : t.toNat ≤ 2
    · obtain ⟨⟨m, x⟩, q, -⟩ := GoM.ok_of_triple (zstdgo.meanings.correct t) (Int.ofNat_le.2 h)
      exact ⟨x, fun _ => ⟨m, q⟩⟩
    · exact ⟨default, fun c => absurd c h⟩
  obtain ⟨x, X⟩ := Classical.axiomOfChoice X
  exact ⟨fun d b t => match d, b with
    | some d, some b => match zstdgo.fseDecoder.readAndBuild (some d.wide) (some ⟨b.b, b.off⟩) t (some (x t)) with
      | .ok (e, d', b') => .ok (e, d'.map .of, b'.map fun b => ⟨b.b, b.off⟩)
      | _ => default
    | _, _ => default, x, X, fun d b t e d' b' h => by simp only [h]⟩
theorem probable_of {t : tableIndex} {d e : zstdgo.fseDecoder} (v : zstdgo.valid d.norm d.symbolLen d.actualTableLog) (n : zstdgo.known t d.symbolLen) (l : zstdgo.allowed t d.actualTableLog) (k : zstdgo.kept d e) : probable t (.of e) := by
  obtain ⟨k1, k2, k3⟩ := k
  have z := congrArg List.length k3
  simp only [List.length_map, Array.length_toList] at z
  refine ⟨z.trans v.2.2.2.1, ?_, ?_, ?_⟩
  · show e.symbolLen.toNat ≤ _; rw [k1]; exact n
  · show e.actualTableLog.toNat ≤ _; rw [k2]; exact l
  · show Zstd.Fse.Valid e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)
    rw [k1, k2, k3]; exact zstdgo.Valid_of v
theorem decoded.readNCount.contract (h : IsCall) : spec := by
  obtain ⟨x, hx, h⟩ := h
  have hx : ∀ t : tableIndex, t.toNat ≤ 2 → zstdgo.rows t (x t) ∧ zstdgo.full (x t) := fun t c => by
    obtain ⟨m, q⟩ := hx t c
    obtain ⟨_, q', ⟨-, f⟩, r⟩ := GoM.ok_of_triple (zstdgo.meanings.correct t) (Int.ofNat_le.2 c)
    rw [q] at q'; cases q'; exact ⟨r, f⟩
  refine fun d b t => Go2Lean.Std.triple_of fun ⟨⟨⟨⟨⟨d0, n⟩, b0⟩, i⟩, l⟩, t2⟩ => ?_
  rcases d with _ | d; · exact absurd rfl d0
  rcases b with _ | b; · exact absurd rfl b0
  have t2' : t.toNat ≤ 2 := Int.ofNat_le.1 t2
  have s512 : ((d.wide.dt.size : Nat) : Int) = 512 := by
    show (((List.replicate 512 (0 : UInt64)).toArray.size : Nat) : Int) = 512
    rw [List.size_toArray, List.length_replicate]; rfl
  have B : ((((some (⟨b.b, b.off⟩ : zstdgo.byteReader)) ≠ none) ∧ (0 ≤ b.off.toInt)) ∧ (b.off.toInt ≤ (b.b.size : Int))) ∧ (b.b.size : Int) < 4611686018427387904 := ⟨⟨⟨Option.some_ne_none _, i.1⟩, i.2⟩, l⟩
  have D : ((some d.wide ≠ none) ∧ (d.wide.norm.size : Int) = 256) ∧ (d.wide.dt.size : Int) = 512 := ⟨⟨Option.some_ne_none _, n⟩, s512⟩
  obtain ⟨⟨e, d', b'⟩, q, p1, p2, p3, -, -⟩ := GoM.ok_of_triple (zstdgo.fseDecoder.readAndBuild.of zstdgo.fseDecoder.readNCount.correct (some d.wide) (some ⟨b.b, b.off⟩) t (some (x t))) ⟨⟨⟨D, Option.some_ne_none _⟩, (hx t t2').2⟩, B, t2, (hx t t2').1⟩
  obtain ⟨⟨e1, d1, b1⟩, q', P⟩ := GoM.ok_of_triple (zstdgo.fseDecoder.readAndBuild.probs (some d.wide) (some ⟨b.b, b.off⟩) t (some (x t)) ⟨D, B, t2⟩ ⟨Option.some_ne_none _, (hx t t2').2⟩) trivial
  rw [q] at q'; cases q'
  refine ⟨_, h d b t e d' b' q, fun z => ?_, fun z => ?_⟩
  all_goals
    obtain ⟨d0', -⟩ := p1 z
    obtain ⟨⟨⟨b0', o1⟩, o2⟩, s⟩ := p2 z
    rcases d' with _ | d'; · exact absurd rfl d0'
    rcases b' with _ | b'; · exact absurd rfl b0'
  · exact ⟨⟨Option.some_ne_none _, Option.some_ne_none _⟩, s⟩
  · obtain ⟨a, v, n, l, k⟩ := P z
    have pr := probable_of v n l k
    have on : b.off.toInt ≤ b'.off.toInt := by
      by_cases y : b.off = b.b.len
      · obtain ⟨_, q', c⟩ := GoM.ok_of_triple (zstdgo.ended' d.wide ⟨b.b, b.off⟩ t (some (x t)) y D.1.2 s512 t2 B.2) trivial
        rw [q] at q'; cases q'; exact absurd z c
      · refine zstdgo.read_on (p3 z) i.1 o1 (Int.lt_iff_le_and_ne.2 ⟨i.2, fun w => y (Int64.toInt_inj.1 (w.trans (Slice.toInt_len _).symm))⟩)
    exact ⟨⟨⟨⟨by first | exact pr.1 | exact congrArg Int.ofNat pr.1, o1, o2⟩, on⟩, pr⟩, p3 z⟩
end encgo
