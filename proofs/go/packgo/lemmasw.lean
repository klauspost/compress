import packgo.lemmas
import Bridge.PackSteps
/-! What holds between the parts of huff0's `compress`. -/
open Go2Lean Std.WP Bridge Zstd.Written
namespace packgo
variable {d e v w s x : Scratch} {src : Slice UInt8} {i m want : Int64} {use four : Bool}

/-- These are names of their own, so that no tactic opens them. -/
def during (s x : Scratch) : Prop := (view s).During (view x)
def knows (x : Scratch) (src : Slice UInt8) : Prop := (view x).prev.lens ≠ [] ∧ Known (view x).prev.lens (B src)
theorem during.ready (h : during s x) : ready x := Pk.During.ready h
theorem during.hard (h : during s x) : hard four s x src := Pk.During.hard h
theorem during.log (h : during s x) : (x.TableLog.toNat : Int) = s.TableLog.toNat := Int.ofNat_inj.2 (Pk.During.log h)
theorem during.wrote (h : during s x) (w : wrote x v) : during s v := Pk.During.wrote h w

/-- `v` is `s` without the old table if `Reuse` says so. -/
def Cut (s v : Scratch) : Prop := (view v) = { view s with prev := (view v).prev } ∧ if (view s).reuse = .none then (view v).prev.lens = [] else (view v).prev = (view s).prev
theorem reuse_none {s : Scratch} : (view s).reuse = .none ↔ s.Reuse = 2 := by
  show policy s.Reuse.toNat = _ ↔ _
  rw [← UInt8.toNat_inj, show (2 : UInt8).toNat = 2 from rfl]
  unfold policy; repeat' split
  all_goals simp_all
theorem cut_same (h : ¬ s.Reuse = 2) : Cut s s := ⟨rfl, by rw [ite_eq_right fun q => h (reuse_none.1 q)]⟩
theorem cut_none {t : Slice cTableEntry} (h : s.Reuse = 2) (z : (t.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) : Cut s { s with prevTable := t } := by
  refine ⟨rfl, ?_⟩
  rw [ite_eq_left (reuse_none.2 h)]
  show t.data.toList.map _ = []
  rw [Int.sub_self] at z
  have z : t.data.size = 0 := Int.ofNat_inj.1 z
  rw [← Array.length_toList] at z
  rw [List.length_eq_zero_iff.1 z]; rfl
theorem begun_cut (h : begun s src) (c : Cut s v) : begun v src := by
  have h : (view s).Begun (B src) := h
  show (view v).Begun (B src)
  have ok : (view v).prev.Ok := by
    have c := c.2; split at c
    · exact .inl c
    · rw [c]; exact h.prev
  rw [c.1]; exact ⟨ok, h.counts, h.most, h.restore, h.out, h.log, h.src⟩

theorem most_none (h : begun s src) : s.maxCount = 0 :=
  Int64.toInt_inj.1 (by rw [Int.natAbs_eq_zero.1 (show s.maxCount.toInt.natAbs = 0 from (show (view s).Begun (B src) from h).most)]; rfl)
/-- The histogram's owner: nothing but `count` and `symbolLen` is another. -/
theorem during_of (g : begun s src) (c : Cut s v) (h : counted v w src m use) : during s { w with clearCount := true, maxCount := 0 } := by
  have g : (view s).Begun (B src) := g
  have g' : (view v).Begun (B src) := begun_cut g c
  obtain ⟨-, h1, h2, -⟩ := h
  have h1 : view w = { view v with counts := (view w).counts, syms := (view w).syms } := h1
  have q {α} (f : Pk → α) : f (view w) = f { view v with counts := (view w).counts, syms := (view w).syms } := congrArg f h1
  have r {α} (f : Pk → α) : f (view v) = f { view s with prev := (view v).prev } := congrArg f c.1
  have p : (view w).prev = (view v).prev := q Pk.prev
  refine ⟨(q Pk.reuse).trans (r Pk.reuse), ?_, ?_, (q Pk.restore).trans g'.restore, rfl, rfl, h2.1, (q Pk.table).trans g'.out.2, (q Pk.log).trans (r Pk.log)⟩
  · show (view w).prev.lens = [] ∨ _ ∧ (view w).prev = _
    rw [p]; have c := c.2; split at c
    · exact .inl c
    · exact .inr ⟨by assumption, c⟩
  · show (view w).prev.Ok; rw [p]; exact g'.prev
/-- What holds when a table is chosen. -/
structure Mid (s v : Scratch) (src : Slice UInt8) (want : Int64) (use : Bool) : Prop where
  during : during s v
  two : two v src
  use : use = true → v.Reuse = 0 → knows v src
  out : v.Out.data.size = 0
  want : want.toInt ≤ src.data.size
theorem mid_of (g : begun s src) (c : Cut s v) (h : counted v w src m use) (hw : want.toInt ≤ src.data.size) (l : ¬ src.len ≤ m) : Mid s { w with clearCount := true, maxCount := 0 } src want use := by
  have g' : (view v).Begun (B src) := begun_cut g c
  have d := during_of g c h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have h1 : view w = { view v with counts := (view w).counts, syms := (view w).syms } := h1
  have q {α} (f : Pk → α) : f (view w) = f { view v with counts := (view w).counts, syms := (view w).syms } := congrArg f h1
  have l : m.toInt.toNat < (B src).length := by rw [Int64.le_iff_toInt_le, len_int] at l; rw [B_len]; omega
  refine ⟨d, ⟨h2, h3, two_of h2 h3 below h4 l, ⟨(q Pk.src).trans g'.src.1, g'.src.2.2⟩, ?_⟩, fun u _ => h6 u, ?_, hw⟩
  · show 5 ≤ (view w).log ∧ (view w).log ≤ 11; rw [q Pk.log]; exact g'.log
  · have o : (view w).out = [] := (q Pk.out).trans g'.out.1
    rw [← B_len]; exact congrArg List.length o
theorem want_le {x : Int64} {n : UInt8} (h : 0 ≤ x.toInt) : (x - if n.toNat < 64 then x >>> Int64.ofNat n.toNat else if x < 0 then -1 else 0).toInt ≤ x.toInt := by
  have hx := x.toInt_lt
  suffices ∀ y : Int64, 0 ≤ y.toInt → y.toInt ≤ x.toInt → (x - y).toInt ≤ x.toInt by
    split
    · have e : (x >>> Int64.ofNat n.toNat).toInt = x.toInt >>> ((Int64.ofNat n.toNat).toBitVec.smod 64).toNat := by
        show ((x.toBitVec.sshiftRight' _)).toInt = _
        rw [BitVec.toInt_sshiftRight']; rfl
      rw [Int.shiftRight_eq_div_pow] at e
      have p : (0 : Int) < ((2 ^ ((Int64.ofNat n.toNat).toBitVec.smod 64).toNat : Nat) : Int) := Int.natCast_pos.2 (Nat.two_pow_pos _)
      exact this _ (by rw [e]; exact Int.ediv_nonneg h (Int.le_of_lt p)) (by rw [e]; exact Int.ediv_le_self _ h)
    · split
      · next q => rw [Int64.lt_iff_toInt_lt] at q; exact absurd h (Int.not_le.2 q)
      · exact this 0 (Int.le_refl _) h
  intro y h1 h2
  rw [Int64.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]; omega
theorem not_more (h : counted v w src m use) : ¬ src.len < m := by
  obtain ⟨h0, -, h2, -, -, h5, -⟩ := h
  have := count_most h2 h5
  rw [B_len] at this; rw [Int64.lt_iff_toInt_lt, len_int]; omega
theorem knows_of (h : counted v w src m use) (u : use = true) : knows { w with clearCount := true, maxCount := 0 } src := h.2.2.2.2.2.2 u
theorem single_of (D : during s x) (h : counted v w src m use) (l : src.len ≤ m) : single four s x src := by
  have n := not_more h
  obtain ⟨h0, -, h2, -, -, ⟨k, h5⟩, -⟩ := h
  rw [Int64.lt_iff_toInt_lt, len_int] at n; rw [Int64.le_iff_toInt_le, len_int] at l
  exact Pk.During.single D (one_byte h2 ⟨k, h5.trans (by rw [B_len]; omega)⟩)
theorem inc_some : ¬ ErrIncompressible = none := nofun
theorem rle_some : ¬ ErrUseRLE = none := nofun
theorem inc_rle : ¬ Err.isSentinel ErrIncompressible "github.com/klauspost/compress/proofs/go/packgo.ErrUseRLE" = true := by decide
theorem rle_inc : ¬ Err.isSentinel ErrUseRLE "github.com/klauspost/compress/proofs/go/packgo.ErrIncompressible" = true := by decide
theorem usable_of (D : during s x) (k : knows x src) : usable x src :=
  have c := (show Pk.During _ _ from D).ok.resolve_left k.1
  ⟨c.1, c.2, k.2⟩
theorem reuse_allow {s : Scratch} : (view s).reuse = .allow ↔ s.Reuse = 0 := by
  show policy s.Reuse.toNat = _ ↔ _
  rw [← UInt8.toNat_inj, show (0 : UInt8).toNat = 0 from rfl]
  unfold policy; repeat' split
  all_goals simp_all
theorem empty {α} [Inhabited α] {t : Slice α} (z : (t.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) : t.data.toList = [] := by
  rw [Int.sub_self] at z
  exact List.length_eq_zero_iff.1 ((Array.length_toList).trans (Int.ofNat_inj.1 z))
variable {o o' q : Slice UInt8} {p t : Slice cTableEntry} {l : UInt8} {r : Option Err}
theorem not_allow {b : Bool} {r : UInt8} {y : Scratch} (u : (b && use) = true) (h : r = 1 ∧ b = true ∨ ¬ r = 1 ∧ ∃ a, y = a ∧ b = decide (a.Reuse = 3)) : y.Reuse = r → ¬ r = 0 := by
  intro e
  obtain ⟨rfl, -⟩ | ⟨-, a, rfl, q⟩ := h
  · decide
  · rw [q, e] at u; rw [of_decide_eq_true ((Bool.and_eq_true _ _).mp u).1]; decide
/-- The old table was not good enough, or `compressor` failed, and it is dropped. -/
theorem mid_drop (M : Mid s x src want use) : ∀ (v : Scratch) (o : Slice UInt8) (p : Slice cTableEntry) (h : wrote { x with actualTableLog := x.prevTableLog, cTable := x.prevTable } v) (r : ¬ x.Reuse = 0)
    (hp : (p.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) (ho : (o.data.size : Int) = Int64.toInt 0 - Int64.toInt 0), Mid s { v with Out := o, prevTable := p, actualTableLog := x.actualTableLog, cTable := x.cTable } src want use := by
  intro v o p h r hp ho
  have h : view v = { view x with cur := (view x).prev, out := (view v).out } := h
  have q {α} (f : Pk → α) : f (view v) = f { view x with cur := (view x).prev, out := (view v).out } := congrArg f h
  obtain ⟨d, T, u, -, w⟩ := M
  have d : (view s).During (view x) := d
  have T : (view x).Two (B src) := T
  have e : p.data.toList.map (·.nBits.toNat) = [] := by rw [empty hp]; rfl
  refine ⟨⟨(q Pk.reuse).trans d.reuse, .inl e, .inl e, (q Pk.restore).trans d.restore, (q Pk.most).trans d.most, (q Pk.clear).trans d.clear, ?_, (q Pk.table).trans d.table, (q Pk.log).trans d.log⟩, ?_, fun _ z => ?_, ?_, w⟩
  · show (view v).counts.length = 256; rw [q Pk.counts]; exact d.size
  · have k : (view v).counts = (view x).counts := q Pk.counts
    have k1 : (view v).syms = (view x).syms := q Pk.syms
    have k2 : (view v).src = (view x).src := q Pk.src
    have k3 : (view v).log = (view x).log := q Pk.log
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Tally (view v).counts _; rw [k]; exact T.tally
    · show Last (view v).counts (view v).syms; rw [k, k1]; exact T.last
    · show ∃ i, i < (view v).syms - 1 ∧ (view v).counts.getD i 0 ≠ 0; rw [k, k1]; exact T.two
    · show (view v).src = _ ∧ _; rw [k2]; exact T.src
    · show 5 ≤ (view v).log ∧ (view v).log ≤ 11; rw [k3]; exact T.log
  · exact absurd (reuse_allow.1 ((q Pk.reuse).symm.trans (reuse_allow.2 z))) r
  · rw [← Array.length_toList, empty ho]; rfl
theorem wrote_prev (h : wrote x v) : (view v).prev = (view x).prev := by
  have h : view v = { view x with out := (view v).out } := h
  have e := congrArg Pk.prev h; exact e
/-- The old table was good enough. -/
theorem prefer_ok (D : during s x) (k : knows x src) (z : x.Out.data.size = 0) : ∀ (v : Scratch) (o' : Slice UInt8) (r : Option Err)
    (h : wrote { x with actualTableLog := x.prevTableLog, cTable := x.prevTable } v) (g : r = none → streams four v x.Out src o') (n : r = none) (hl : o'.data.size < src.data.size),
    packs four s { v with Out := o', OutData := o', actualTableLog := x.actualTableLog, cTable := x.cTable } src o' true := by
  intro v o' r h g n hl
  have W := wrote_back (s := x) (o := x.Out) (o' := o') (x := o') h
  have G := laid_of (s := x) (o := x.Out) (o' := o') (x := o') h g (Option.not_isSome_iff_eq_none.2 n) (by rw [z]; rfl)
  have D' := D.wrote W
  have e : (view { v with Out := o', OutData := o', actualTableLog := x.actualTableLog, cTable := x.cTable }).prev = (view x).prev := wrote_prev W
  refine D'.reused G (by rw [B_len, B_len]; exact hl) ?_
  rw [e]; exact k.1
theorem reused_ok (D : during s x) (k : (view x).prev.lens ≠ []) (h : wrote x v) (g : laid four v src o') (e : eq v.OutData o') (hl : (o'.data.size : Int) < src.data.size) :
    packs four s v src o' true := by
  cases e
  have e : (view v).prev = (view x).prev := wrote_prev h
  exact Pk.During.reused (D.wrote h) g (by rw [B_len, B_len]; omega) (by rw [e]; exact k)

/-- `t` and `l` are the old table before the call, which `RestorePrevTable` goes back to. -/
def Old (s : Scratch) (t : Slice cTableEntry) (x : Scratch) : Prop := if (view s).reuse = .none then (tab t x.prevTableLog).lens = [] else tab t x.prevTableLog = (view s).prev
theorem old_of (c : Cut s v) (h : counted v w src m use) : Old s v.prevTable { w with clearCount := true, maxCount := 0 } := by
  obtain ⟨-, h1, -⟩ := h
  have h1 : view w = { view v with counts := (view w).counts, syms := (view w).syms } := h1
  have p : w.prevTableLog = v.prevTableLog := UInt8.toNat_inj.1 (congrArg (fun x : Pk => x.prev.L) h1)
  unfold Old; dsimp only; rw [p]; exact c.2
theorem old_wrote (O : Old s t x) (h : wrote x v) : Old s t v := by
  have h : view v = { view x with out := (view v).out } := h
  have p : v.prevTableLog = x.prevTableLog := UInt8.toNat_inj.1 (congrArg (fun x : Pk => x.prev.L) h)
  unfold Old; rw [p]; exact O
theorem old_drop (O : Old s t x) : ∀ (v : Scratch) (o : Slice UInt8) (p : Slice cTableEntry), wrote { x with actualTableLog := x.prevTableLog, cTable := x.prevTable } v →
    Old s t { v with Out := o, prevTable := p, actualTableLog := x.actualTableLog, cTable := x.cTable } :=
  fun v _ _ h => (old_wrote (x := { x with actualTableLog := x.prevTableLog, cTable := x.prevTable }) (v := v) O h : Old s t v)

/-! What `Mid` gives. -/
theorem Mid.count (M : Mid s x src want use) : (x.count.data.size : Int) = 256 := congrArg Int.ofNat (c_len.symm.trans M.two.tally256)
theorem Mid.syms (M : Mid s x src want use) : (x.symbolLen.toNat : Int) ≤ 256 := Int.ofNat_le.2 M.two.nums.2.2.2.2.1
theorem Mid.bytes (M : Mid s x src want use) : 1 ≤ (src.data.size : Int) ∧ (src.data.size : Int) ≤ 262143 := by
  have := M.two.nums; rw [B_len] at this; omega
theorem used_both {b : Bool} {r : UInt8} (h : (decide (r = 0) && b) = true) : r = 0 ∧ b = true := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h; exact ⟨of_decide_eq_true a, b⟩
theorem Mid.old (M : Mid s x src want use) (h : (decide (x.Reuse = 0) && use) = true) : knows x src := M.use (used_both h).2 (used_both h).1
/-- The old table has a code for the last symbol. -/
theorem Mid.size (M : Mid s x src want use) (h : (decide (x.Reuse = 0) && use) = true) {c : Slice UInt32} (z : (c.data.size : Int) = x.symbolLen.toNat) : (c.data.size : Int) ≤ x.prevTable.data.size := by
  have T : (view x).Two (B src) := M.two
  have z' := T.last.2.2.1
  rw [T.tally.2] at z'
  have := ((M.old h).2 _ (List.count_pos_iff.1 (Nat.pos_of_ne_zero z'))).1
  have l : (view x).prev.lens.length = x.prevTable.data.size := by simp
  have : x.symbolLen.toNat - 1 < x.prevTable.data.size := l ▸ this
  omega
theorem Mid.reused {b : Bool} (M : Mid s x src want use) (h : (decide (x.Reuse = 0) && use) = true) (w : wrote x v) (g : laid four v src o') (e : eq v.OutData o') (u : b = true)
    (hl : (o'.data.size : Int) < src.data.size) : packs four s v src o' b := by cases u; exact reused_ok M.during (M.old h).1 w g e hl
theorem none_or {e : Option Err} {n : String} {p : Prop} (h : e = none ∨ Err.isSentinel e n = true) : (e = none ∨ p) ∨ Err.isSentinel e n = true := h.elim (fun h => .inl (.inl h)) .inr
theorem one_name {e : Option Err} (h : e = none ∨ Err.isSentinel e "github.com/klauspost/compress/proofs/go/packgo.ErrIncompressible" = true)
    (g : Err.isSentinel e "github.com/klauspost/compress/proofs/go/packgo.ErrUseRLE" = true) : False := by
  obtain rfl | h := h
  · cases g
  · unfold Err.isSentinel at h g
    split at g
    · dsimp only at h
      exact absurd ((eq_of_beq h).symm.trans (eq_of_beq g)) (by decide)
    · cases g
theorem fits_want {y : Scratch} {r : Option Err} (h : (r.isNone = true ∧ ∃ a : Scratch, y = a ∧ true = decide (a.Out.len < want)) ∨ ¬ r.isNone = true ∧ False) (w : want.toInt ≤ src.data.size) :
    r = none ∧ y.Out.data.size < src.data.size := by
  obtain ⟨n, a, rfl, l⟩ | ⟨-, h⟩ := h
  · have l : y.Out.len < want := of_decide_eq_true l.symm
    rw [Int64.lt_iff_toInt_lt, len_int] at l
    exact ⟨Option.isNone_iff_eq_none.1 n, by omega⟩
  · exact h.elim
theorem during_back (D : during s x) : ∀ (v : Scratch) (o' q : Slice UInt8), wrote { x with actualTableLog := x.prevTableLog, cTable := x.prevTable } v →
    during s { v with Out := o', OutData := q, actualTableLog := x.actualTableLog, cTable := x.cTable } := fun _ _ _ h => D.wrote (wrote_back (o := x.Out) h)
end packgo
