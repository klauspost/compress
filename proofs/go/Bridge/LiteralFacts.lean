import TCB.Literals
import Bridge.PackedFacts
/-! What the encoder may ask for again after the literals of a block, in each way in which `encodeBlock` can write them. `w` is the `Scratch` that huff0 gets, and `e` is what it leaves. -/
namespace Zstd.Written
variable {d w e e' : Held} {dict : Option Held} {four : Bool} {log : Nat} {src out table data h : List Nat}
/-- The encoder has no table that a decoder doesn't have, if it had none before. -/
def Stays (w e : Held) : Prop := ∀ h, (w.standing none).Agrees h → (e.standing none).Agrees h
theorem standing_none (r : d.reuse = .none) : d.standing none = ⟨[], [], 0⟩ := ite_eq_left r
theorem standing_some (r : d.reuse ≠ .none) : d.standing none = d.prev := ite_eq_right r
theorem Stays.empty (r : e.reuse = .none) : Stays w e := fun _ _ => .inl (by rw [standing_none r])
theorem Stays.of_prev (n : w.reuse ≠ .none) (p : e.prev = w.prev) : Stays w e := fun h a => by
  by_cases r : e.reuse = .none
  · exact Stays.empty r h a
  · rw [standing_some r, p]; rwa [standing_some n] at a
theorem Stays.of_none (p : e.prev.lens = []) : Stays w e := fun h a => by
  by_cases r : e.reuse = .none
  · exact Stays.empty r h a
  · rw [standing_some r]; exact .inl p
theorem Stays.refl (w : Held) : Stays w w := fun _ a => a
theorem Stays.left (r : e.reuse = w.reuse) (l : Left w e) : Stays w e := l.1.elim .of_none fun l => .of_prev l.1 l.2
/-- The table from before the call. -/
theorem Stays.old (o : if w.reuse = .none then e.old.lens = [] else e.old = w.prev) (p : e'.prev = e.old) : Stays w e' := by
  split at o
  · exact .of_none (by rw [p]; exact o)
  · next n => exact .of_prev n (p.trans o)
theorem Packed.stays_back (h : Packed four log src w e (.packed out table data false)) (c : e'.restore = true) (o : e'.old = e.old) : Stays w e'.restored :=
  .old h.2.2.2.2.2.2.2 (by unfold Held.restored; rw [ite_eq_left c]; exact o)
theorem Packed.stays_again (h : Packed four log src w e (.packed out table data true)) (p : e'.prev = e.prev) : Stays w e' :=
  .of_prev h.2.2.2.1 (p.trans h.2.2.2.2.2.2.1)
theorem restored_twice (d : Held) : d.restored.restored = d.restored := by
  unfold Held.restored; by_cases c : d.restore = true
  · simp [c]
  · simp [c]
/-- What it gets in the place of a dictionary's table. -/
theorem standing_moved {s : Held} (p : w.prev = s.prev) (r : w.reuse = .allow) : d.standing (some s) = w.standing none := by
  rw [standing_some (by rw [r]; nofun), p]; rfl
theorem Stays.raw (s : Stays w e) (z : Sized 0 src.length h) : Continues w none e none (h ++ src) src := fun t a => ⟨t, .raw z, s t a⟩
theorem Stays.rle {v : Nat} (s : Stays w e) (n : 0 < src.length) (z : Sized 1 src.length h) (l : ∀ b ∈ src, src.head? = some b) (hv : src.head? = some v) : Continues w none e none (h ++ [v]) src := fun t a => by
  have q : src = List.replicate src.length v := List.eq_replicate_iff.2 ⟨rfl, fun b m => (Option.some.inj ((l b m).symm.trans hv))⟩
  refine ⟨t, ?_, s t a⟩
  have := Literals.rle (old := t) (v := v) n z
  rwa [← q] at this
theorem Packed.fresh (p : Packed four log src w e (.packed out table data false)) (z : Sizes 2 four src.length out.length h) (r : e'.reuse = .allow) (q : e'.prev = e.prev) : Continues w none e' none (h ++ out) src :=
  fun _ _ => ⟨_, .packed z (packedBack _ _ _ _ _ _ _ _ p), .inr (by rw [standing_some (by rw [r]; nofun), q])⟩
theorem Packed.again (p : Packed four log src w e (.packed out table data true)) (z : Sizes 3 four src.length out.length h) (r : e'.reuse = .allow) (q : e'.prev = e.prev) : Continues w none e' none (h ++ out) src := fun t a => by
  have s := p.stays_again q t a
  rw [standing_some p.2.2.2.1] at a
  exact ⟨t, .again (a.resolve_left p.2.2.2.2.1) z p.2.2.2.2.2.1, s⟩
theorem Continues.of {sect : List Nat} (q : d.standing dict = w.standing none) (c : Continues w none e none sect src) : Continues d dict e none sect src := fun h a => c h (q ▸ a)
theorem Undoes.of {fresh : Bool} (q : d.standing dict = w.standing none) (s : Stays w (if fresh then e.restored else e)) : Undoes d dict e fresh := fun h a => s h (q ▸ a)
end Zstd.Written
