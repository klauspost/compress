import TCB.Section
import Bridge.WrittenFacts
import Bridge.TableFacts
import Bridge.DecFacts
/-! What stands in front of the bitstream of the sequences has one meaning. -/
namespace Zstd.Written
open Zstd.Seq Zstd.Dec Zstd.Input

theorem described_mode {p old m b k} (h : Described p old m b k) : m < 4 := by cases h <;> decide
theorem described_one {p old had m b b' k k' x y} (o : ∀ t, old = some t → had = some t) (hb : ∀ v ∈ b ++ x, v < 256) (A : Described p old m b k) (B : Described p had m b' k') (e : b ++ x = b' ++ y) :
    b = b' ∧ k = k' ∧ x = y := by
  cases A with
  | predefined => cases B; exact ⟨rfl, rfl, e⟩
  | rle _ => cases B; cases e; exact ⟨rfl, rfl, rfl⟩
  | fse _ _ _ _ a => cases B with | fse _ _ _ _ b =>
    have q := b.more (z := y); rw [← e] at q
    obtain ⟨rfl, rfl, n⟩ := (a.more (z := x)).one hb q
    obtain ⟨rfl, rfl⟩ := List.append_inj e n; exact ⟨rfl, rfl, rfl⟩
  | again a => cases B with | again b => rw [o _ a] at b; cases b; exact ⟨rfl, rfl, e⟩
theorem many_one {n m : Nat} {x y : List Nat} (_ : ∀ b ∈ howMany n ++ x, b < 256) (_ : ∀ b ∈ howMany m ++ y, b < 256) (e : howMany n ++ x = howMany m ++ y) : n = m ∧ x = y := by
  unfold howMany at *
  split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> simp_all <;> omega
theorem oneFront : OneFront := by
  intro old had n n' k k' a a' x y o hb A B e
  obtain ⟨m, by1, d, ea⟩ := A; obtain ⟨m', by1', d', ea'⟩ := B
  have hb' := hb; rw [e] at hb'
  have e0 := e
  subst ea; subst ea'
  simp only [List.append_assoc, List.cons_append] at hb hb' e
  obtain ⟨len, e⟩ := many_one hb hb' e
  simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨em, e⟩ := e
  have b1 := described_mode (d .ll); have b2 := described_mode (d .off); have b3 := described_mode (d .ml)
  have c1 := described_mode (d' .ll); have c2 := described_mode (d' .off); have c3 := described_mode (d' .ml)
  have bl : ∀ v ∈ by1 .ll ++ (by1 .off ++ (by1 .ml ++ x)), v < 256 := fun v hv => hb v (by simp only [List.mem_append, List.mem_cons] at hv ⊢; grind)
  try simp only [List.append_assoc] at e
  have m1 : m .ll = m' .ll := by omega
  have m2 : m .off = m' .off := by omega
  have m3 : m .ml = m' .ml := by omega
  obtain ⟨-, k1, e⟩ := described_one (o .ll) bl (d .ll) (m1 ▸ d' .ll) e
  obtain ⟨-, k2, e⟩ := described_one (o .off) (fun v hv => bl v (by simp only [List.mem_append] at hv ⊢; grind)) (d .off) (m2 ▸ d' .off) e
  obtain ⟨-, k3, e⟩ := described_one (o .ml) (fun v hv => bl v (by simp only [List.mem_append] at hv ⊢; grind)) (d .ml) (m3 ▸ d' .ml) e
  subst e
  exact ⟨len, funext fun p => by cases p <;> assumption, List.append_cancel_right e0, rfl⟩
end Zstd.Written
