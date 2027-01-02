import TCB.Block
import Bridge.LiteralFacts
import Bridge.HeaderFacts
/-! A block that has only literals. -/
namespace Zstd.Written
variable {last : Bool} {d w e : Held} {dict dict' : Option Held} {src : List Nat}
theorem Alone.of {out : List Nat} (q : d.standing dict = w.standing none) (c : Alone last w none e dict' out src) : Alone last d dict e dict' out src := fun h a => c h (q ▸ a)
theorem Stays.alone_raw (s : Stays w e) (z : src.length ≤ 2 ^ 17) : Alone last w none e none (top last 0 src.length ++ src) src := fun t a => ⟨t, .raw z, rfl, s t.tree a⟩
/-- Nothing is compressed, so a table of the dictionary can wait for the next block. -/
theorem alone_wait (r : e.standing dict = d.standing dict) (z : src.length ≤ 2 ^ 17) : Alone last d dict e dict (top last 0 src.length ++ src) src := fun t a => ⟨t, .raw z, rfl, r ▸ a⟩
theorem Stays.alone_rle {v : Nat} (s : Stays w e) (n : 0 < src.length) (z : src.length ≤ 2 ^ 17) (l : ∀ b ∈ src, src.head? = some b) (hv : src.head? = some v) :
    Alone last w none e none (top last 1 src.length ++ [v]) src := fun t a => by
  have q : src = List.replicate src.length v := List.eq_replicate_iff.2 ⟨rfl, fun b m => (Option.some.inj ((l b m).symm.trans hv))⟩
  refine ⟨t, ?_, rfl, s t.tree a⟩
  have := Block.rle (last := last) (h := t) (v := v) n z
  rwa [← q] at this
theorem Continues.alone {sect : List Nat} (c : Continues w none e none sect src) (z : sect.length + 1 ≤ 2 ^ 17) : Alone last w none e none (top last 2 (sect.length + 1) ++ (sect ++ [0])) src := fun t a => by
  obtain ⟨h', l, g⟩ := c t.tree a
  have b : (sect ++ [0]).length = sect.length + 1 := by simp
  exact ⟨⟨h', t.tables⟩, by rw [← b]; exact .compressed (b ▸ z) l (.inl ⟨rfl, rfl, rfl⟩), rfl, g⟩
end Zstd.Written
