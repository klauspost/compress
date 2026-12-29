import TCB.Packed
import Bridge.StreamLoops
import Bridge.WrittenFacts
/-! What `Packs` gives the decoder, and that a `Scratch` stays ready between the calls. -/
namespace Zstd.Written
open Zstd.Huff Zstd.Input

/-- Streams behind something else are streams on their own. -/
theorem Streams.alone {four : Bool} {dst bs src lens : List Nat} {L : Nat} (h : Streams four dst (dst ++ bs) src lens L) : Streams four [] bs src lens L := by
  cases four with
  | false =>
    obtain ⟨x, e, r⟩ := h
    cases List.append_cancel_left e
    exact ⟨_, rfl, r⟩
  | true =>
    obtain ⟨n, x, e, r⟩ := h
    cases List.append_cancel_left e
    exact ⟨n, _, rfl, r⟩

theorem packedBack : PackedBack := by
  rintro four log src d e out table data ⟨rfl, -, some, ok, hdr, st, -⟩
  have c := (ok.resolve_left some).1
  obtain ⟨_, ws, e1, taken, whole, lens, one, log'⟩ := readBack [] table _ data _ c.complete hdr
  cases e1
  obtain ⟨_, e2, hdr⟩ := hdr
  cases e2
  exact ⟨ws, data, taken, whole, lens, one, log', st.alone, reads_some, _, rfl, by rw [← lens, List.map_dropLast, weights_back whole.low] at hdr; exact hdr⟩

theorem Held.Ready.restored {d : Held} (h : d.Ready) : d.restored.Ready := by
  unfold Held.restored
  split
  next r => exact ⟨h.old r, nofun, h.most, h.clean⟩
  next => exact h

theorem chain : Chain :=
  ⟨⟨.inl rfl, nofun, rfl, .inr fun _ h => List.eq_of_mem_replicate h⟩, fun _ h => h.restored, fun _ _ h k => ⟨k.prev, nofun, h.most, h.clean⟩⟩
end Zstd.Written
