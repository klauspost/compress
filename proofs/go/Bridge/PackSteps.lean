import Bridge.PackFacts
/-! What a call of huff0's `compress` leaves, from the parts that it runs. -/
namespace Zstd.Written
open Zstd.Huff

/-- What holds from the histogram on: `x` may be left as it is, by an error or by a call that uses the old table. -/
structure Pk.During (d x : Pk) : Prop where
  reuse : x.reuse = d.reuse
  prev : x.prev.lens = [] ∨ d.reuse ≠ .none ∧ x.prev = d.prev
  ok : x.prev.Ok
  restore : x.restore = false
  most : x.most = 0
  clear : x.clear = true
  size : x.counts.length = 256
  table : x.table = []
  log : x.log = d.log
variable {d x y e : Pk} {src : List Nat} {four : Bool} {log : Nat}
theorem Pk.During.ready (h : d.During x) : x.Ready := ⟨⟨h.ok, fun r => (by rw [show x.held.restore = false from h.restore] at r; cases r), h.most, .inl h.clear⟩, h.size⟩
theorem Pk.During.left (h : d.During x) : Left d.held x.held := ⟨h.prev, h.restore⟩
theorem Pk.During.hard (h : d.During x) : Packs four log src d.held x.held .incompressible := ⟨h.ready.1, h.reuse, h.left⟩
theorem Pk.During.single (h : d.During x) (s : ∀ b ∈ src, src.head? = some b) : Packs four log src d.held x.held .rle := ⟨h.ready.1, h.reuse, s, h.left⟩
/-- The old table is used. -/
theorem Pk.During.reused {out : List Nat} (h : d.During x) (s : Streams four [] out src x.prev.lens x.prev.L) (l : out.length < src.length) (n : x.prev.lens ≠ []) :
    Packs four log src d.held x.held (.packed out x.table out true) := by
  obtain ⟨r, p⟩ := h.prev.resolve_left n
  rw [p] at n s
  exact ⟨h.ready.1, h.reuse, h.table, rfl, l, r, n, s, p, h.restore⟩
/-- The new table is used. `y` is what is left then. -/
theorem Pk.During.fresh {out data : List Nat} (h : d.During x) (c : Code x.cur.lens x.cur.vals x.cur.L) (cl : x.cur.L ≤ 11) (sm : x.cur.lens ≠ []) (hd : Appended [] y.table x.cur.lens x.cur.L)
    (s : Streams four y.table out src x.cur.lens x.cur.L) (o : out = y.table ++ data) (l : out.length < src.length)
    (e1 : y.reuse = x.reuse) (e2 : y.prev = x.cur) (e3 : if d.reuse = .none then y.old.lens = [] else y.old = d.prev) (dp : d.prev.Ok) (e4 : y.restore = true) (e5 : y.most = 0) (e6 : y.clear = true) :
    Packs four log src d.held y.held (.packed out y.table data false) := by
  have ok : y.prev.Ok := e2 ▸ .inr ⟨c, cl⟩
  refine ⟨⟨ok, fun _ => ?_, e5, .inl e6⟩, e1.trans h.reuse, o, l, ?_, ok, ?_, ?_, e4, e3⟩
  · show y.old.Ok
    split at e3
    · exact .inl e3
    · exact e3 ▸ dp
  · show y.prev.lens ≠ []; rw [e2]; exact sm
  · show Appended [] y.table y.prev.lens y.prev.L; rw [e2]; exact hd
  · show Streams four y.table out src y.prev.lens y.prev.L; rw [e2]; exact s

/-! How it stays so. -/
theorem Pk.During.like (h : d.During x) (e1 : y.reuse = x.reuse) (e2 : y.prev = x.prev) (e3 : y.restore = x.restore) (e4 : y.most = x.most) (e5 : y.clear = x.clear) (e6 : y.counts = x.counts)
    (e7 : y.table = x.table) (e8 : y.log = x.log) : d.During y :=
  ⟨e1.trans h.reuse, e2 ▸ h.prev, e2 ▸ h.ok, e3.trans h.restore, e4.trans h.most, e5.trans h.clear, e6 ▸ h.size, e7.trans h.table, e8.trans h.log⟩
theorem Pk.During.wrote (h : d.During x) (w : x.Wrote y) : d.During y := h.like (w ▸ rfl) (w ▸ rfl) (w ▸ rfl) (w ▸ rfl) (w ▸ rfl) (w ▸ rfl) (w ▸ rfl) (w ▸ rfl)
theorem Pk.During.built (h : d.During x) (w : x.Built y src) : d.During y := h.like (w.1 ▸ rfl) (w.1 ▸ rfl) (w.1 ▸ rfl) (w.1 ▸ rfl) (w.1 ▸ rfl) (w.1 ▸ rfl) (w.1 ▸ rfl) (w.1 ▸ rfl)
/-- The histogram is all of one byte. -/
theorem one_byte {c : List Nat} (h : Tally c src) (k : ∃ k, c.getD k 0 = src.length) : ∀ b ∈ src, src.head? = some b := by
  obtain ⟨k, e⟩ := k
  rw [h.2] at e
  have a := List.count_eq_length.1 e
  intro b hb
  cases src with
  | nil => cases hb
  | cons x l => rw [List.head?_cons, ← a x List.mem_cons_self, ← a b hb]
theorem count_most {c : List Nat} {m : Nat} (h : Tally c src) (k : ∃ k, c.getD k 0 = m) : m ≤ src.length := by
  obtain ⟨k, rfl⟩ := k; rw [h.2]; exact List.count_le_length
/-! `Compress`: `prepare`, and then `compress`. -/
/-- What a call does depends on these two alone. -/
theorem Packs.of_prepared {p d e : Held} {log' : Nat} {r : Result} (a : p.reuse = d.reuse) (b : p.prev = d.prev) (h : Packs four log src p e r) (n : r ≠ .refused) : Packs four log' src d e r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans a, ?_⟩
  cases r with
  | packed o t q u => cases u <;> (unfold Packed at *; dsimp only at *; rw [← a, ← b]; exact h3)
  | rle => unfold Packed Left at *; dsimp only at *; rw [← a, ← b]; exact h3
  | incompressible => unfold Packed Left at *; dsimp only at *; rw [← a, ← b]; exact h3
  | refused => exact absurd rfl n
theorem Pk.Ready.unrestored (h : d.Ready) : Pk.Ready { d with restore := false } := ⟨⟨h.1.prev, nofun, h.1.most, h.1.clean⟩, h.2⟩
end Zstd.Written
