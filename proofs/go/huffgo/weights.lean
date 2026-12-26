import huffgo.lemmast
import fsego.main
/-! The contract of `fseWeights`, which stands for `ReadTable`'s call of `fse.Decompress`, from what is proved of `fse.Decompress`. -/
open Go2Lean Std.WP
namespace huffgo
/-- `g` is `fse.Decompress` with a `Scratch` whose limit is 255 and whose output begins empty in `s.huffWeight`. Up to 255 weights have room there. -/
def Scratch.fseWeights.IsCallOf (g : Option Scratch → Slice UInt8 → GoM (Int64 × Option Go2Lean.Err × Option Scratch)) : Prop := ∀ (s : Scratch) (x : Slice UInt8), s.huffWeight.data.size = 256 → ∃ f : fsego.Scratch, f.norm.data.size = 256 ∧ f.DecompressLimit.toInt = 255 ∧
  ∀ out err f', fsego.Decompress x (some f) = .ok (out, err, f') → ∃ n s', g (some s) x = .ok (n, err, some s') ∧ n.toInt = out.data.size ∧ s'.huffWeight.data.size = 256 ∧
    (out.data.size ≤ 255 → s'.huffWeight.data.toList.take out.data.size = out.data.toList)
/-- **Trusted**: `ReadTable`'s call is one. -/
def Scratch.fseWeights.IsCall : Prop := IsCallOf Scratch.fseWeights
/-- That asks for nothing impossible: some function is one, which puts zeros behind the output. -/
theorem Scratch.fseWeights.possible : ∃ g, IsCallOf g := by
  let pad (l : List UInt8) := (l ++ List.replicate 256 0).take 256
  have len (l) : (pad l).length = 256 := by show (List.take 256 (l ++ List.replicate 256 0)).length = 256; rw [List.length_take, List.length_append, List.length_replicate]; omega
  let f0 : fsego.Scratch := { DecompressLimit := 255 }
  refine ⟨fun s x => match s, fsego.Decompress x (some f0) with
    | some s, .ok (out, err, _) => .ok (Int64.ofNat out.data.size, err, some { s with huffWeight := Slice.mk (pad out.data.toList).toArray (by rw [List.size_toArray, len]; decide) })
    | _, _ => default, fun s x _ => ⟨f0, ?_, by decide, fun out err f' h => ⟨_, _, by simp only [h]; rfl, Int64.toInt_ofNat_of_lt out.size_lt, ?_, fun h => ?_⟩⟩⟩
  · show (List.replicate 256 (0 : Int16)).toArray.size = 256; rw [List.size_toArray, List.length_replicate]
  · show (pad out.data.toList).toArray.size = 256; rw [List.size_toArray, len]
  · show (pad out.data.toList).take _ = _
    simp only [pad]; rw [List.take_take, Nat.min_eq_left (by omega), ← Array.length_toList, List.take_left]
theorem Scratch.fseWeights.contract (h : IsCall) : spec := by
  refine fun s x => Go2Lean.Std.triple_of fun ⟨⟨⟨hs, h256⟩, hx⟩, low⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  obtain ⟨f, f1, f2, call⟩ := h s x (Int.ofNat_inj.1 h256)
  have low : fsego.low6 x 0 := by
    have low : Zstd.Huff.stream (x.data.toList.map (·.toNat)) % 16 ≤ 1 := low
    show Zstd.Huff.stream (x.data.toList.map (·.toNat)) / 2 ^ (8 * (0 : Int64).toInt.toNat) % 16 ≤ 1
    rw [show (0 : Int64).toInt.toNat = 0 from rfl]; simpa using low
  obtain ⟨⟨out, err, f'⟩, e, good, bad⟩ := GoM.ok_of_triple (fsego.Decompress.correct x (some f)) ⟨⟨⟨⟨Option.some_ne_none _, Int.ofNat_inj.2 f1⟩, f2⟩, hx⟩, low⟩
  obtain ⟨n, s', e', n1, n2, n3⟩ := call out err f' e
  have n1' : n.toInt = (out.size : Int) := n1
  refine ⟨_, e', ⟨⟨Option.some_ne_none _, Int.ofNat_inj.2 n2⟩, by show 0 ≤ n.toInt; omega⟩, fun q => ?_, fun q => bad (q.imp id fun q => by show 255 < (out.size : Int); have : 255 < n.toInt := q; omega)⟩
  have q2 : n.toInt ≤ 255 := q.2
  have w : Zstd.Input.Sole x.data.size (x.data.toList.map (·.toNat)) (out.data.toList.map (·.toNat)) := good ⟨q.1, by show (out.size : Int) ≤ 255; omega⟩
  show Zstd.Input.Sole x.data.size (x.data.toList.map (·.toNat)) ((s'.huffWeight.data.toList.map (·.toNat)).take n.toInt.toNat)
  rw [← List.map_take, show n.toInt.toNat = out.data.size by omega, n3 (by omega)]; exact w
end huffgo
