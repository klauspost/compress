import TCB.Whole
import Bridge.FileFacts
import Bridge.PartFacts
/-! What `EncodeAll` does with its blocks makes a frame. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input
/-- There is a decoder for each dictionary. -/
theorem Starts.someone (g : Option FromDict) : ∃ a, Starts g a := by
  cases g with
  | none => exact ⟨begins, rfl⟩
  | some g => exact ⟨⟨⟨g.lit.map fun s => (s.prev.lens, s.prev.L), g.tables⟩, g.prev, g.content⟩, fun s h => .inr (by rw [h]; rfl), fun _ _ h => h, rfl, rfl⟩
theorem Between.first {g w t} (B : ∀ a, Starts g a → t.Right a.keeps) : Between g w False [] [] t :=
  fun a h => ⟨a, False.elim, fun _ => .inl ⟨rfl, rfl⟩, (List.append_nil _).symm, B a h⟩
/-- One turn of the loop. -/
theorem Between.next {g w} {last : Bool} {blocks done out org lits : List Nat} {d e : Thinks} {p : Prev} {l : List Num} (B : Between g w False blocks done d) (F : Found g w blocks p l lits org)
    (S : ∀ dict, Splits w dict last d e p l lits org out) (wd : d.lit.Waits d.dict) (z : org.length ≤ min w (2 ^ 17)) : Between g w (last = true) (blocks ++ out) (done ++ org) e.reset := fun a h => by
  obtain ⟨b, -, R, hb, r⟩ := B a h
  obtain ⟨c, s, hc, rc⟩ := turn (R not_false) r (F a h) (S _) wd z
  refine ⟨c, fun x => x ▸ s, fun x => .inr ((Bool.not_eq_true _ ▸ x : last = false) ▸ s), by rw [hc, hb, List.append_assoc], rc⟩
/-- What `encode` needs of the sequences. -/
theorem Found.makes {g w} {blocks done org lits : List Nat} {d : Thinks} {p : Prev} {l : List Num} (B : Between g w False blocks done d) (F : Found g w blocks p l lits org) :
    Small l ∧ ∃ window hist r, Makes window hist p l lits org r := by
  obtain ⟨a, h⟩ := Starts.someone g
  obtain ⟨b, -, R, -, -⟩ := B a h
  obtain ⟨sm, F⟩ := F a h
  obtain ⟨-, r, m⟩ := F b (R not_false)
  exact ⟨sm, _, _, r, m⟩
/-- A match finder that finds nothing keeps its promise. -/
theorem Found.nothing {g : Option FromDict} {w : Nat} {blocks org : List Nat} : Found g w blocks ⟨0, 0, 0⟩ [] org org := by
  refine fun a _ => ⟨(fun _ h => by cases h), fun b _ => ⟨⟨.inl rfl, .inl rfl, .inl rfl⟩, ⟨0, 0, 0⟩, ?_⟩⟩
  exact ⟨[], org.length, org.map (BitVec.ofNat 8), b.hist.map (BitVec.ofNat 8), rfl, rfl, rfl⟩
/-- The whole file. -/
theorem File.of {sum : List Nat → Nat} {bare : Prop} {h : Head} {g : Option FromDict} {head blocks org skip : List Nat} (H : Heads h head) (n : ∀ n, h.size = some n → n = org.length)
    (B : ∀ a, Starts g a → ∃ b, Steps h.window a.hist.length true a blocks b ∧ b.hist = a.hist ++ org) (s : skip = [] ∨ ¬ bare ∧ Skippable skip) : File sum bare h g org (head ++ blocks ++ (if h.sum then le 4 (sum org) else []) ++ skip) := by
  refine ⟨_, skip, rfl, s, fun a q => ?_⟩
  obtain ⟨b, B, e⟩ := B a q
  exact ⟨head, blocks, b, H, n, B, e, rfl⟩
/-- A frame of no bytes: one Raw_Block of none. -/
theorem File.none {sum : List Nat → Nat} {bare : Prop} {g : Option FromDict} {head : List Nat} (H : Heads ⟨0, some 0, 0, false⟩ head) : File sum bare ⟨0, some 0, 0, false⟩ g [] (head ++ top true 0 0) := by
  refine ⟨_, [], (List.append_nil _).symm, .inl rfl, fun a q => ⟨head, top true 0 0, ⟨a.keeps, a.prev, a.hist⟩, H, fun n h => by cases h; rfl, ?_, (List.append_nil _).symm, (List.append_nil _).symm⟩⟩
  have B : Block true a.keeps a.keeps (top true 0 ([] : List Nat).length ++ []) [] [] := .raw (Nat.zero_le _)
  have := Steps.one (window := 0) (dict := a.hist.length) (org := []) (r := a.prev) B ⟨by simp, by simp [top, le_length]⟩ ⟨[], 0, [], a.hist.map (BitVec.ofNat 8), rfl, rfl, by simp⟩
  simpa using this
/-- What a reader gets. -/
theorem oneFile : OneFile := by
  rintro sum bare h h' g a org org' file out x y ⟨frame, skip, rfl, p, F⟩ s k hb ho R e
  rw [List.append_assoc] at e
  obtain ⟨a1, -, a3, a4⟩ := oneFrame sum h h' a frame out org org' (skip ++ x) y k ho (fun v m => hb v (List.mem_append.2 (.inl m))) (F a s) R e
  exact ⟨a1, a3, skip, a4, p⟩
end Zstd.Written
