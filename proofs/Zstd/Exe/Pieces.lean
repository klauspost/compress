import Zstd.Copy.Seq
import Zstd.Exe.Code
/-! The blocks of `executeSimple`, as the pieces that the proofs are about: hints for what is needed soon, the copies of a sequence, and the rest. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Exe
open Zstd.Asm Zstd.Copy
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls

/-- The architecture, as the kind of processor that huff0 distinguishes. -/
def kd : Arch → Huff.V | .amd64 => .amd64 | .arm64 => .arm64
def labs : Labs Lab := ⟨.copy_1_end, .check_offset, .error_match_off_too_big, .copy_4_loop, .copy_4_end, .copy_all_from_history, .copy_5_end, .copy_match, .copy_overlapping_match,
  .copy_2_long, .copy_slow_3, .copy_3_blocks, .handle_loop,
  .copy_1_loop, .copy_1_small, .copy_1_move_3, .copy_1_move_1or2, .copy_1_move_4through7, .copy_1_move_8through16,
  .copy_4_loop, .copy_4_small, .copy_4_move_3, .copy_4_move_4through7, .copy_4_move_8through16,
  .copy_5_loop, .copy_5_small, .copy_5_move_3, .copy_5_move_1or2, .copy_5_move_4through7, .copy_5_move_8through16,
  .copy_2_loop, .copy_2_small, .copy_2_move_3, .copy_2_move_1or2, .copy_2_move_4through7, .copy_2_move_8through16, .copy_2_end, .copy_1, .copy_2, .copy_3⟩
theorem blocks (a : Arch) (z : Slack) : Blocks (code a z) .exe (kd a) z labs := by
  cases a <;> cases z <;>
  exact ⟨⟨rfl, rfl, rfl, fun h => (by cases h), rfl, rfl⟩, ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, by
    first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl⟩⟩

/-! ### Hints -/
/-- The hint for the sequence `d` bytes on, if it is before the end of those that get hints, which `re` has. -/
def re : Arch → R | .amd64 => .f0 | .arm64 => .f1
def hnt (a : Arch) (d : Nat) (ino skip : Lab) : List (Ln Lab) := match a with
  | .amd64 => [.i (.mov .r11 (.r .f0)), .i (.lea .r12 ⟨.k0, .ax, none, d, 0, .x1⟩), .i (.cmp .r12 (.r .r11)), .jcc .ae skip, .i (.mov .r12 (.r .f1)),
      .i (.ld 8 .r11 ⟨.k1, .ax, none, d, 0, .x1⟩), .i (.add .r12 .r12 (.r .r11)), .i (.mov .r13 (.r .r12)), .i (.ld 8 .r11 ⟨.k1, .ax, none, d + 16, 0, .x1⟩),
      .i (.sub .r13 .r13 (.r .r11)), .i (.mov .r11 (.r .f2)), .i (.cmp .r13 (.r .r11)), .jcc .ae ino, .i (.mov .r11 (.r .f3)), .i (.add .r13 .r13 (.r .r11)), .jmp ino]
  | .arm64 => (if d = 0 then .i (.mov .r12 (.r .ax)) else .i (.add .r12 .ax (.i d))) :: [.i (.cmp .r12 (.r .f1)), .jcc .ae skip,
      .i (.ld 8 .r11 ⟨.k1, .ax, none, d, 0, .x1⟩), .i (.add .f0 .f0 (.r .r11)), .i (.mov .r13 (.r .f0)), .i (.ld 8 .r11 ⟨.k1, .ax, none, d + 16, 0, .x1⟩),
      .i (.sub .r13 .r13 (.r .r11)), .i (.cmp .r13 (.r .f2)), .jcc .ae ino, .i (.add .r13 .r13 (.r .f3)), .jmp ino]
def ino (a : Arch) (d : Nat) (skip : Lab) : List (Ln Lab) := .i (.prefetch ⟨.k0, .r13, none, 0, 0, .x1⟩) :: .i (.prefetch ⟨.k0, .r13, none, 64, 0, .x1⟩) ::
  .i (.ld 8 .r11 ⟨.k1, .ax, none, d + 8, 0, .x1⟩) :: match a with
    | .amd64 => [.i (.add .r12 .r12 (.r .r11)), .i (.mov .f1 (.r .r12)), .jmp skip]
    | .arm64 => [.i (.add .f0 .f0 (.r .r11)), .jmp skip]
/-- What a hint changes. -/
def hcl : Arch → List R | .amd64 => [.r11, .r12, .r13, .f1] | .arm64 => [.r11, .r12, .r13, .f0]

variable {W : World} {Q : St → Prop} {s : St} {a : Arch} {z : Slack}
theorem hnt_ok {d ax e : Nat} {l skip : Lab} (hl : code a z l = ino a d skip) (hx : s.get .ax = ax) (he : s.get (re a) = e) (b1 : W.base .k1 ≤ ax)
    (b2 : ax + d < e → ax + d + 24 ≤ W.base .k1 + W.len .k1) (hi : W.base .k1 + W.len .k1 < 281474976710656) (hd : ax + d < W64)
    (go : ∀ s', But (hcl a) .k2 s s' → s'.mem .k2 = s.mem .k2 → Run (code a z) W Q (code a z skip) s') : Run (code a z) W Q (hnt a d l skip) s := by
  have key : ∀ s', But (hcl a) .k2 s s' → s'.mem .k2 = s.mem .k2 → s'.get .ax = ax → ax + d < e → Run (code a z) W Q (code a z l) s' := by
    intro s' b m h h'
    have b2 := b2 h'
    rw [hl]
    cases a <;> simp only [ino] <;>
    · repeat y1 [h]
      refine .jmp (go _ (b.trans (by bt [hcl])) ?_) <;> rd [m]
  cases a
  · simp only [hnt]
    dsimp only [re] at he
    repeat y1 [hx, he]
    refine Run.br (decide (e ≤ ax + d)) (by simp only [holds, St.fls]; exact congrArg some (by show (!decide _) = _; rw [← decide_not]; exact decide_eq_decide.mpr (by omega)))
      (fun h => ?_) fun h => ?_
    · refine go _ (by bt [hcl]) ?_ <;> rd []
    · have h := Nat.lt_of_not_le (of_decide_eq_false h)
      have b2 := b2 h
      repeat y1 [hx, he]
      refine Run.br _ (by simp only [holds, St.fls]; rfl) (fun _ => ?_) fun _ => ?_
      · refine key _ (by bt [hcl]) ?_ ?_ h <;> rd [hx]
      · repeat y1 [hx, he]
        refine .jmp (key _ (by bt [hcl]) ?_ ?_ h) <;> rd [hx]
  · simp only [hnt]
    dsimp only [re] at he
    have rest : ∀ s1, But (hcl .arm64) .k2 s s1 → s1.mem .k2 = s.mem .k2 → s1.get .r12 = ax + d → Run (code .arm64 z) W Q ((hnt .arm64 d l skip).drop 1) s1 := by
      intro s1 b m h1
      have hx := (b.r .ax (by decide)).trans hx; have he := (b.r .f1 (by decide)).trans he
      simp only [hnt, List.drop_succ_cons, List.drop_zero]
      repeat y1 [hx, he, h1]
      refine Run.br (decide (e ≤ ax + d)) (by simp only [holds, St.fls]; exact congrArg some (by show (!decide _) = _; rw [← decide_not]; exact decide_eq_decide.mpr (by omega)))
        (fun h => ?_) fun h => ?_
      · refine go _ (b.trans (by bt [hcl])) ?_ <;> rd [m]
      · have h := Nat.lt_of_not_le (of_decide_eq_false h)
        have b2 := b2 h
        repeat y1 [hx, he, h1]
        refine Run.br _ (by simp only [holds, St.fls]; rfl) (fun _ => ?_) fun _ => ?_
        · refine key _ (b.trans (by bt [hcl])) ?_ ?_ h <;> rd [hx, m]
        · repeat y1 [hx, he, h1]
          refine .jmp (key _ (b.trans (by bt [hcl])) ?_ ?_ h) <;> rd [hx, m]
    simp only [hnt, List.drop_succ_cons, List.drop_zero] at rest
    split
    · subst d
      y1 [hx, he]
      refine rest _ (by bt [hcl]) ?_ ?_ <;> rd []
    · y1 [hx, he]
      refine rest _ (by bt [hcl]) ?_ ?_ <;> rd []

/-! ### The other blocks -/
/-- The labels of the hints: what comes behind each, and the part of it that loads. -/
def skp : Nat → Lab
  | 0 => .prefetch_skip_0 | 1 => .prefetch_skip_1 | 2 => .prefetch_skip_2 | 3 => .prefetch_skip_3 | 4 => .prefetch_skip_4 | 5 => .prefetch_skip_5
  | 6 => .prefetch_skip_6 | 7 => .prefetch_skip_7 | _ => .prefetch_skip_8
def inp : Nat → Lab
  | 0 => .prefetch_in_out_0 | 1 => .prefetch_in_out_1 | 2 => .prefetch_in_out_2 | 3 => .prefetch_in_out_3 | 4 => .prefetch_in_out_4 | 5 => .prefetch_in_out_5
  | 6 => .prefetch_in_out_6 | 7 => .prefetch_in_out_7 | _ => .prefetch_in_out_8
theorem inp_eq (a : Arch) (z : Slack) : ∀ i, i < 9 → code a z (inp i) = ino a (24 * i) (skp i) := by
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => cases a <;> cases z <;> rfl
theorem skp_eq (a : Arch) (z : Slack) : ∀ i, i < 7 → code a z (skp i) = hnt a (24 * (i + 1)) (inp (i + 1)) (skp (i + 1)) := by
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => cases a <;> cases z <;> rfl
theorem skp7_eq (a : Arch) (z : Slack) : code a z (skp 7) = [.jmp .main_loop] := by cases a <;> cases z <;> rfl
theorem main_eq (a : Arch) (z : Slack) : code a z .main_loop = hnt a (24 * 8) (inp 8) (skp 8) := by cases a <;> cases z <;> rfl
/-- The three numbers of a sequence, and then its copies. -/
theorem skp8_eq (a : Arch) (z : Slack) : code a z (skp 8) = .i (.ld 8 .r11 ⟨.k1, .ax, none, 0, 0, .x1⟩) :: .i (.ld 8 .r12 ⟨.k1, .ax, none, 16, 0, .x1⟩) ::
    .i (.ld 8 .r13 ⟨.k1, .ax, none, 8, 0, .x1⟩) :: lits .exe (kd a) labs z := by cases a <;> cases z <;> rfl
/-- To the next one. -/
def nxt (a : Arch) : List (Ln Lab) := .i (.add .ax .ax (.i 24)) :: (match a with | .amd64 => .i (.inc .dx) | .arm64 => .i (.add .dx .dx (.i 1))) ::
  [.i (.cmp .dx (.r .cx)), .jcc .b .main_loop, .jmp .loop_finished]
theorem nxt_eq (a : Arch) (z : Slack) : code a z .handle_loop = nxt a := by cases a <;> cases z <;> rfl
/-- The two ends, with the result `r`. -/
def fin (a : Arch) (r : Nat) : List (Ln Lab) := match a with
  | .amd64 => [.i (.retb (.i r)), .i (.arg .ax 0), .i (.st 8 ⟨.k0, .ax, none, 24, 0, .x1⟩ .dx), .i (.st 8 ⟨.k0, .ax, none, 104, 0, .x1⟩ .di),
      .i (.subm .si ⟨.k0, .ax, none, 80, 0, .x1⟩), .i (.st 8 ⟨.k0, .ax, none, 112, 0, .x1⟩ .si), .ret]
  | .arm64 => [.i (.mov .t2 (.i r)), .i (.retb (.r .t2)), .i (.arg .ax 0), .i (.st 8 ⟨.k0, .ax, none, 24, 0, .x1⟩ .dx), .i (.st 8 ⟨.k0, .ax, none, 104, 0, .x1⟩ .di),
      .i (.ld 8 .t2 ⟨.k0, .ax, none, 80, 0, .x1⟩), .i (.sub .si .si (.r .t2)), .i (.st 8 ⟨.k0, .ax, none, 112, 0, .x1⟩ .si), .ret]
theorem done_eq (a : Arch) (z : Slack) : code a z .loop_finished = fin a 1 := by cases a <;> cases z <;> rfl
theorem bad_eq (a : Arch) (z : Slack) : code a z .error_match_off_too_big = fin a 0 := by cases a <;> cases z <;> rfl
end Zstd.Exe
