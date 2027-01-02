import Zstd.Tac
import Zstd.Blocks.Code
/-! The loop over blocks of 32 bytes, which `Sum64` and `writeBlocks` share. Only the places that it reads matter here, and not the numbers that it computes. -/
namespace Zstd.Xxh
open Zstd.Asm

/-- The register that an instruction computes a part of the hash in: arithmetic without a constant. -/
def hashes : I → Option R
  | .add d _ (.r _) | .sub d _ (.r _) | .mul d _ _ | .xor d _ _ | .rol d _ _ | .neg d _ | .zero d | .addg d _ | .mulg d _
  | .madd d .. | .xrol d .. | .xshr d .. => some d
  | _ => none
/-- Such an instruction leaves some number there, and some flags. -/
theorem Run.hash {Lab} {code : Lab → List (Ln Lab)} {W : World} {Q s c} {i : I} {d : R} (e : hashes i = some d) (o : ok W s i)
    (h : ∀ v z b l n, Run code W Q c ((s.set d v).fls z b l n)) : Run code W Q (.i i :: c) s := by
  refine .i o ?_
  have same : ∀ v, s.set d v = (s.set d v).fls s.zf s.cf s.lf s.sf := fun v => by cases d <;> rfl
  cases i with
  | add _ _ x | sub _ _ x => cases x <;> cases e; exact h ..
  | mul | xor | rol | neg | zero | addg | mulg => cases e; exact h ..
  | madd | xrol | xshr => cases e; dsimp only [next]; rw [same]; exact h ..
  | _ => cases e
/-- Runs an instruction, and forgets it if it is a number of the hash. -/
macro "h1" : tactic => `(tactic| first
  | (refine Run.hash rfl (by first | exact trivial | (dsimp only [ok, Rd]; omega)) ?_; intro _ _ _ _ _; dsimp only [St.set, St.fls])
  | x1)

/-- The instructions before the first jump. -/
def lead {Lab} : List (Ln Lab) → List I
  | .i x :: c => x :: lead c
  | _ => []
/-- The loop's, which are those of `writeBlocks`; and its jump back. -/
def body (a : Arch) : List I := lead (Blocks.code a .loop)
def again : Arch → Cond | .amd64 => .le | .arm64 => .nz .si

/-- Before block `i` of `n` bytes from `B` on. -/
def Before (B n i : Nat) (s : St) : Arch → Prop
  | .amd64 => s.si = B + 32 * i ∧ s.bx = B + n - 32
  | .arm64 => s.bx = B + 32 * i ∧ s.si = n / 32 - i
/-- After the last: what is read next is behind the blocks. The registers that the functions need later are as they were in `s0`. -/
def After (B n : Nat) (s0 s : St) : Arch → Prop
  | .amd64 => s.si = B + n / 32 * 32 ∧ s.bx = B + n - 32
  | .arm64 => s.bx = B + n / 32 * 32 ∧ s.t3 = s0.t3 ∧ s.cx = s0.cx
def Same (s0 s : St) : Arch → Prop
  | .amd64 => s.ax = s0.ax
  | .arm64 => s.t3 = s0.t3 ∧ s.cx = s0.cx

variable {W : World} {n : Nat}
theorem loop {Lab} {code : Lab → List (Ln Lab)} {l : Lab} {rest : List (Ln Lab)} {Q : St → Prop} (a : Arch) (h : code l = (body a).map .i ++ .jcc (again a) l :: rest)
    (len : W.len .k1 = n) (hi : W.base .k1 + n < 281474976710656) {s0 : St} (out : ∀ s, After (W.base .k1) n s0 s a → Same s0 s a → Run code W Q rest s) :
    ∀ d i s, n / 32 - i = d → 32 * i + 32 ≤ n → Before (W.base .k1) n i s a → Same s0 s a → Run code W Q (code l) s := by
  intro d
  induction d with
  | zero => intro i s e f; omega
  | succ d ih =>
    intro i s e f b k
    rw [h]
    cases a
    · obtain ⟨b1, b2⟩ := b
      simp only [Same] at k
      simp only [body, lead, Blocks.code, Blocks.amd64, List.map, List.cons_append, List.nil_append, again]
      repeat (h1; try simp only [b1, b2])
      xl c
      · exact ih (i + 1) _ (by omega) (by omega) ⟨by dsimp only; omega, rfl⟩ k
      · exact out _ ⟨by dsimp only; omega, rfl⟩ k
    · obtain ⟨b1, b2⟩ := b
      simp only [Same] at k
      simp only [body, lead, Blocks.code, Blocks.arm64, List.map, List.cons_append, List.nil_append, again]
      repeat (h1; try simp only [b1, b2])
      xj c
      · exact ih (i + 1) _ (by omega) (by omega) ⟨by dsimp only; omega, by dsimp only; omega⟩ k
      · exact out _ ⟨by dsimp only; omega, k⟩ k
end Zstd.Xxh
