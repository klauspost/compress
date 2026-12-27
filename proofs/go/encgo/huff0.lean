import TCB.Call.Literals
import packgo.call
/-! The contracts of zstd's calls of huff0, from what is proved of the functions in `packgo`. -/
open Go2Lean Std.WP Zstd.Written
namespace encgo
theorem each_list {α β : Type} {f : α → β} {s : Slice α} : (each f s).data.toList = s.data.toList.map f := by unfold each; simp
theorem pk_there (s : huff0Scratch) : let t := s.there; (pk% t) = (pk% s) := by simp [huff0Scratch.there, each_list, Function.comp_def]
theorem pk_back (s : packgo.Scratch) : let t := huff0Scratch.back s; (pk% t) = (pk% s) := by simp [huff0Scratch.back, each_list, Function.comp_def]
section
variable {f : Slice UInt8 → Option packgo.Scratch → GoM (Slice UInt8 × Bool × Option Err × Option packgo.Scratch)} {g : Slice UInt8 → Option huff0Scratch → GoM (Slice UInt8 × Bool × Option Err × Option huff0Scratch)}
theorem there_ready {s : huff0Scratch} (h : able s) : packgo.ready s.there := by
  have e := pk_there s; dsimp only at e
  show (_ : Pk).Ready; rw [e]; exact h
theorem back_ready {t : packgo.Scratch} (h : packgo.ready t) : able (.back t) := by
  have e := pk_back t; dsimp only at e
  show (_ : Pk).Ready; rw [e]; exact h
theorem packs_back {four : Bool} {s : huff0Scratch} {t : packgo.Scratch} {src : List Nat} {r : Result} (h : let q := s.there; Packs four (pk% q).log src (pk% q).held (pk% t).held r) :
    let q := huff0Scratch.back t; Packs four (pk% s).log src (pk% s).held (pk% q).held r := by
  have e := pk_there s; have e' := pk_back t; dsimp only at e e' h ⊢
  rw [e] at h; rw [e']; exact h
theorem other_sentinel {e : Option Err} {a b : String} (h : Err.isSentinel e a = true) (n : (a == b) = false) : Err.isSentinel e b = false := by
  unfold Err.isSentinel at *; split at h
  · rw [beq_iff_eq.1 h]; exact n
  · cases h
theorem possible_call {f : Slice UInt8 → Option packgo.Scratch → GoM (Slice UInt8 × Bool × Option Err × Option packgo.Scratch)} : ∃ g, Compresses f g := by
  let name (e : Option Err) : Option Err := if e = none then none else if Err.isSentinel e "github.com/klauspost/compress/proofs/go/packgo.ErrIncompressible" then huff0ErrIncompressible else
    if Err.isSentinel e "github.com/klauspost/compress/proofs/go/packgo.ErrUseRLE" then huff0ErrUseRLE else errorsNew default
  refine ⟨fun x s => match s with
    | none => default
    | some s => match f x (some s.there) with
      | .ok (o, b, e, some t) => .ok (o, b, name e, some (.back t))
      | _ => default, fun x s o b e t h => ⟨name e, ?_, by simp only [h]⟩⟩
  dsimp only [name]
  by_cases c0 : e = none
  · subst c0; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩
  rw [ite_eq_right c0]
  split
  · next c1 =>
    refine ⟨⟨nofun, fun x => absurd x c0⟩, by rw [c1]; decide, by rw [other_sentinel c1 (by decide)]; decide⟩
  · split
    · next c1 c2 => exact ⟨⟨nofun, fun x => absurd x c0⟩, by rw [Bool.eq_false_iff.2 c1]; decide, by rw [c2]; decide⟩
    · next c1 c2 => exact ⟨⟨nofun, fun x => absurd x c0⟩, by rw [Bool.eq_false_iff.2 c1]; rfl, by rw [Bool.eq_false_iff.2 c2]; rfl⟩
theorem huff0_possible : Huff0Possible :=
  ⟨possible_call, possible_call,
    ⟨fun s => match s with
      | none => default
      | some s => match packgo.Scratch.RestorePrevTable (some s.there) with
        | .ok (b, some t) => .ok (b, some (.back t))
        | _ => default, fun s b t h => by simp only [h]⟩,
    ⟨fun s src => match s, src with
      | some s, some src => match packgo.Scratch.TransferCTable (some s.there) (some src.there) with
        | .ok (some t) => .ok (some (.back t))
        | _ => default
      | _, _ => default, fun s src t h => by simp only [h]⟩⟩
theorem huff0Compress1X.contract (h : IsCall) : spec := by
  refine fun x s => Go2Lean.Std.triple_of fun ⟨⟨hs, R⟩, n⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  obtain ⟨⟨o, b, e, t⟩, r, ⟨⟨⟨ht, T⟩, L⟩, -⟩, h1, h2, h3, h4⟩ := GoM.ok_of_triple (packgo.Compress1X.correct x (some s.there)) ⟨⟨Option.some_ne_none _, there_ready R⟩, n⟩
  rcases t with _ | t; · exact absurd rfl ht
  obtain ⟨e', ⟨q1, q2, q3⟩, c⟩ := h x s o b e t r
  refine ⟨_, c, ⟨⟨⟨Option.some_ne_none _, back_ready T⟩, L⟩, rfl⟩, fun z => packs_back (h1 (q1.1 z)), fun z => packs_back (h2 (q3 ▸ z)), fun z => packs_back (h3 (q2 ▸ z)), fun z => packs_back (h4 ?_)⟩
  rw [← q2, ← q3]; exact ⟨⟨fun y => z.1.1 (q1.2 y), z.1.2⟩, z.2⟩
theorem huff0Compress4X.contract (h : IsCall) : spec := by
  refine fun x s => Go2Lean.Std.triple_of fun ⟨⟨hs, R⟩, n⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  obtain ⟨⟨o, b, e, t⟩, r, ⟨⟨⟨ht, T⟩, L⟩, -⟩, h1, h2, h3, h4⟩ := GoM.ok_of_triple (packgo.Compress4X.correct x (some s.there)) ⟨⟨Option.some_ne_none _, there_ready R⟩, n⟩
  rcases t with _ | t; · exact absurd rfl ht
  obtain ⟨e', ⟨q1, q2, q3⟩, c⟩ := h x s o b e t r
  refine ⟨_, c, ⟨⟨⟨Option.some_ne_none _, back_ready T⟩, L⟩, rfl⟩, fun z => packs_back (h1 (q1.1 z)), fun z => packs_back (h2 (q3 ▸ z)), fun z => packs_back (h3 (q2 ▸ z)), fun z => packs_back (h4 ?_)⟩
  rw [← q2, ← q3]; exact ⟨⟨fun y => z.1.1 (q1.2 y), z.1.2⟩, z.2⟩
theorem huff0Scratch.RestorePrevTable.contract (h : IsCall) : spec := by
  refine fun s => Go2Lean.Std.triple_of fun ⟨hs, R⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  obtain ⟨⟨b, t⟩, r, ⟨⟨⟨⟨ht, T⟩, D⟩, L⟩, -⟩, -⟩ := GoM.ok_of_triple (packgo.Scratch.RestorePrevTable.correct (some s.there)) ⟨Option.some_ne_none _, there_ready R⟩
  rcases t with _ | t; · exact absurd rfl ht
  refine ⟨_, h s b t r, ⟨⟨Option.some_ne_none _, back_ready T⟩, ?_⟩, L⟩
  have e := pk_there s; have e' := pk_back t; dsimp only at e e'
  exact (congrArg Pk.held e').trans (Eq.trans D (congrArg (fun p : Pk => p.held.restored) e))
theorem huff0Scratch.TransferCTable.contract (h : IsCall) : spec := by
  refine fun s src => Go2Lean.Std.triple_of fun ⟨⟨⟨hs, hc⟩, R⟩, S⟩ => ?_
  rcases s with _ | s; · exact absurd rfl hs
  rcases src with _ | src; · exact absurd rfl hc
  obtain ⟨t, r, ⟨⟨⟨⟨⟨ht, -⟩, T⟩, D⟩, L⟩, -⟩, -⟩ := GoM.ok_of_triple (packgo.Scratch.TransferCTable.correct (some s.there) (some src.there)) ⟨⟨⟨Option.some_ne_none _, Option.some_ne_none _⟩, there_ready R⟩, there_ready S⟩
  rcases t with _ | t; · exact absurd rfl ht
  refine ⟨_, h s src t r, ⟨⟨⟨⟨Option.some_ne_none _, Option.some_ne_none _⟩, back_ready T⟩, ?_⟩, L⟩, rfl⟩
  have e := pk_there s; have e1 := pk_there src; have e' := pk_back t; dsimp only at e e' e1
  exact (congrArg Pk.held e').trans (Eq.trans D (congr (congrArg Held.transferred (congrArg Pk.held e)) (congrArg Pk.held e1)))
end
end encgo
