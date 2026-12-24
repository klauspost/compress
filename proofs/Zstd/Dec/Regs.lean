import Zstd.Dec.Reads
import Zstd.Dec.Code
/-! What `decode` keeps where, and what the small pieces of its blocks do. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)

/-! The registers that only `decode` uses so: how many sequences are left after this one, where this one goes, and the repeated offsets; the number of
extra bits of its offset; and where the reader is in memory, between two sequences. -/
def ri : V → R | .arm64 => .f0 | _ => .f4
def rq : V → R | .bmi2 => .r9 | _ => .r10
def r1 : V → R | .bmi2 => .r10 | _ => .r11
def r2 : V → R | .bmi2 => .r11 | _ => .r12
def r3 : V → R | .bmi2 => .r12 | _ => .r13
def re : V → R | .bmi2 => .r13 | _ => .ax
def rz : V → R | .arm64 => .f1 | _ => .f0
/-- Where a number is in a sequence. -/
def fld : Part → Nat | .ll => 0 | .ml => 8 | .off => 16

/-- What the registers and the memory hold, besides the reader: `n` sequences are left after this one, which goes to `q`. The cells are `w` and the repeated
offsets `x`. So far, the sequences make `S` bytes, and `L` literals are left. -/
structure Env (W : World) (M : K → Nat → Byte) (v : V) (n q S L : Nat) (w : Part → Nat) (x : Prev) (m : Nat → Byte) (s : St) : Prop where
  i : s.get (ri v) = n
  q : s.get (rq v) = q
  p1 : s.get (r1 v) = x.r1
  p2 : s.get (r2 v) = x.r2
  p3 : s.get (r3 v) = x.r3
  t : Tabs .dec v W M s
  w : ∀ p, s.get (rs v p) = w p
  m1 : s.m1 = M .k1
  m7 : s.m7 = M .k7
  m6 : s.m6 = m
  m0 : Upd s.m0 (M .k0) (W.base .k0 + 256) S
  m2 : Upd s.m2 (M .k2) (W.base .k2 + 128) L
variable {W : World} {M : K → Nat → Byte} {v : V} {n q S L : Nat} {w : Part → Nat} {x : Prev} {m : Nat → Byte} {Q : St → Prop}
  {code : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St} {N c r : Nat}

/-- The part of it that the reads do not need. -/
structure Bas (W : World) (M : K → Nat → Byte) (v : V) (q S L : Nat) (x : Prev) (m : Nat → Byte) (s : St) : Prop where
  q : s.get (rq v) = q
  p1 : s.get (r1 v) = x.r1
  p2 : s.get (r2 v) = x.r2
  p3 : s.get (r3 v) = x.r3
  m1 : s.m1 = M .k1
  m6 : s.m6 = m
  m0 : Upd s.m0 (M .k0) (W.base .k0 + 256) S
  m2 : Upd s.m2 (M .k2) (W.base .k2 + 128) L
theorem Env.bas (E : Env W M v n q S L w x m s) : Bas W M v q S L x m s := ⟨E.q, E.p1, E.p2, E.p3, E.m1, E.m6, E.m0, E.m2⟩
theorem ui_eq (v : V) : ui .dec v = ri v := by cases v <;> rfl
theorem ue_eq (v : V) : ue .dec v = re v := by cases v <;> rfl
theorem uz_eq (v : V) : uz .dec v = rz v := by cases v <;> rfl
theorem Env.rdy (E : Env W M v n q S L w x m s) (R : Rdr v N c r s) : Rdy W M .dec v N n w c r s := ⟨R, E.t, E.w, by rw [ui_eq]; exact E.i, E.m7⟩
theorem Env.of (B : Bas W M v q S L x m s) (H : Rdy W M .dec v N n w c r s) : Env W M v n q S L w x m s :=
  ⟨by rw [← ui_eq]; exact H.i, B.q, B.p1, B.p2, B.p3, H.T, H.w, B.m1, H.k, B.m6, B.m0, B.m2⟩
theorem Bas.same (B : Bas W M v q S L x m s) {s' : St} {m' : Nat → Byte} (h6 : s'.m6 = m') (hr : ∀ r, r ∈ [rq v, r1 v, r2 v, r3 v] → s'.get r = s.get r)
    (hm : ∀ k, k ≠ .k6 → s'.mem k = s.mem k) : Bas W M v q S L x m' s' :=
  ⟨(hr _ (by simp)).trans B.q, (hr _ (by simp)).trans B.p1, (hr _ (by simp)).trans B.p2, (hr _ (by simp)).trans B.p3, (hm .k1 (by decide)).trans B.m1, h6,
    by have := hm .k0 (by decide); dsimp only [St.mem] at this; rw [this]; exact B.m0, by have := hm .k2 (by decide); dsimp only [St.mem] at this; rw [this]; exact B.m2⟩

/-- The store of a number that was read. -/
def sto (v : V) (p : Part) : List (Ln Lab) := [.i (.st 8 ⟨.k6, rq v, none, fld p, 0, .x1⟩ (rg v))]
/-- With the numbers `l` in the sequence at `q`. -/
def Inv (W : World) (M : K → Nat → Byte) (v : V) (q S L : Nat) (x : Prev) (m : Nat → Byte) (l : List (Part × Nat)) (s : St) : Prop :=
  Bas W M v q S L x (l.foldr (fun y m => put m (q + fld y.1) 8 (byteOf y.2)) m) s
theorem inv_ok (h1 : W.base .k6 ≤ q) (h2 : q + 24 ≤ W.base .k6 + W.len .k6) (hi : W.base .k6 + W.len .k6 < 281474976710656) (h6 : W.wr .k6 = true) :
    Sto code W Q .dec v (sto v) (Inv W M v q S L x m) where
  keep I K := I.same ((K.m .k6).trans I.m6) (fun r h => K.r r (by cases v <;> revert r <;> decide)) fun k _ => K.m k
  st p l s y rest I hy _ go := by
    have f : fld p ≤ 16 := by cases p <;> decide
    have key := fun s' (hr : ∀ r, s'.get r = s.get r) h6 (hm : ∀ k, k ≠ .k6 → s'.mem k = s.mem k) =>
      go s' ⟨fun r _ => hr r, fun p => hm _ (by cases p <;> decide), hm _ (by decide)⟩ (Bas.same I h6 (fun r _ => hr r) hm)
    have e := I.q; have e6 := I.m6
    subst e hy
    simp only [sto, List.cons_append, List.nil_append]
    cases v <;> dsimp only [rq, St.get] at * <;> simp only [rq, rg] <;>
    · x1
      exact key _ (fun r => by cases r <;> rfl) (congrArg (fun m => put m _ 8 _) e6) (fun k h => by cases k <;> first | rfl | exact absurd rfl h)
/-- The blocks that read. -/
def names : Names Lab := ⟨.main_loop, .fill_end, .fill_byte_by_byte, .fill_check_overread, .fill_2_end, .fill_2_byte_by_byte, .fill_2_check_overread, .error_overread, .skip_update⟩
theorem reads (v : V) (z : Fills) : Reads (Dec.code v z) .dec v z (sto v) names := by
  cases v <;> cases z <;> exact ⟨rfl, rfl, rfl, by first | exact ⟨rfl, rfl, rfl, rfl⟩ | rfl⟩
end Zstd.Dec
