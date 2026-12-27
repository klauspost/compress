import fencgo.lemmasw
import fencgo.lemmasg
import fencgo.lemmash
import TCB.Written
/-! What fse's `Compress` hands from one step to the next: from the histogram to the header. -/
open Go2Lean Bridge Bridge.Sharing Zstd.Written Zstd.Fse
namespace fencgo
variable {d e v : Scratch} {src out : Slice UInt8}
/-! ### The histogram -/
theorem upto_count {n : Nat} : ∀ {l : List Nat}, (∀ v ∈ l, v < n) → upto (fun j => l.count j) n = l.length
  | [], _ => upto_zero fun j _ => rfl
  | a :: l, h => by
    have q := upto_update (n := n) (f := fun j => (a :: l).count j) (g := fun j => l.count j) (h a (by simp)) fun j hj => List.count_cons_of_ne (Ne.symm hj)
    have r := upto_count (l := l) fun v hv => h v (by simp [hv])
    simp only [List.count_cons_self] at q
    rw [List.length_cons]; omega
/-- `d` has the histogram of `src`, whatever it says of the highest count. -/
structure Hist (d : Scratch) (src : Slice UInt8) : Prop where
  norm : d.norm.data.size = 256
  count : d.count.data.size = 256
  codes : d.symbolLen.toNat ≤ 12
  below : ∀ v ∈ nats src, v < d.symbolLen.toNat
  each : ∀ j, j < d.symbolLen.toNat → ct d.count j = (nats src).count j
  last : (nats src).count (d.symbolLen.toNat - 1) ≠ 0
theorem gathered.hist (h : gathered d src) : Hist d src := by obtain ⟨a, b, c, e, f, g, -⟩ := h; exact ⟨a, b, c, e, f, g⟩
theorem Hist.to (h : Hist d src) (u : e.symbolLen = d.symbolLen ∧ e.count = d.count ∧ e.norm = d.norm) : Hist e src := by
  obtain ⟨a, b, c⟩ := u
  refine ⟨by rw [c]; exact h.norm, by rw [b]; exact h.count, by rw [a]; exact h.codes, by rw [a]; exact h.below, ?_, by rw [a]; exact h.last⟩
  rw [a]; intro j hj; rw [← h.each j hj]; unfold ct; rw [b]
/-- The highest count is not 0, so it is never counted again. -/
theorem gathered.some (h : gathered d src) : 1 ≤ d.maxCount.toInt := by
  obtain ⟨-, -, -, -, -, g, -, m⟩ := h
  have := m (d.symbolLen.toNat - 1); have : 1 ≤ (nats src).count (d.symbolLen.toNat - 1) := Nat.one_le_iff_ne_zero.2 g
  unfold nats at this; omega
/-- If not all values are the same, two symbols are used. -/
theorem gathered.two (h : gathered d src) (n : d.maxCount.toInt ≠ (src.data.size : Int)) :
    ∃ i, i < d.symbolLen.toNat - 1 ∧ (nats src).count i ≠ 0 := by
  have hh := h.hist
  obtain ⟨-, -, -, -, -, -, ⟨k, hk⟩, m⟩ := h
  have hk : d.maxCount.toInt = ((nats src).count k : Int) := hk
  have m : ((nats src).count (d.symbolLen.toNat - 1) : Int) ≤ d.maxCount.toInt := m _
  have l : (nats src).length = src.data.size := by simp
  have c := List.count_le_length (a := k) (l := nats src)
  have : ¬ ∀ v ∈ nats src, d.symbolLen.toNat - 1 = v := fun a => by have := List.count_eq_length.2 a; omega
  obtain ⟨v, hv⟩ := Classical.not_forall.1 this
  obtain ⟨hv, ne⟩ := Classical.not_imp.1 hv
  have := hh.below v hv
  exact ⟨v, by omega, Nat.ne_of_gt (List.count_pos_iff.2 hv)⟩
theorem Hist.tally (h : Hist d src) (t : ∃ i, i < d.symbolLen.toNat - 1 ∧ (nats src).count i ≠ 0) (l : (d.actualTableLog.toNat : Int) = 5 ∨ (d.actualTableLog.toNat : Int) = 6)
    (b : d.br.b.data.size = src.data.size) (o : d.br.off.toInt = 0) (s : (src.data.size : Int) ≤ 255) : tally d := by
  obtain ⟨i, hi, ne⟩ := t
  have u := upto_count h.below
  rw [← upto_congr h.each] at u
  have z : (nats src).length = src.data.size := by simp
  have c := h.codes
  have n : 1 ≤ src.data.size := by rw [← z]; exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ne) List.count_le_length
  have p := Nat.pow_le_pow_right (n := 2) (by decide) (show 5 ≤ d.actualTableLog.toNat by omega)
  have v : vals d = src.data.size := by show d.br.b.data.size - _ = _; rw [o, b]; rfl
  refine ⟨⟨h.count, by omega, by omega, by omega, by omega, ?_, ?_, ?_, Or.inr (Nat.le_trans (by omega) p)⟩, h.norm, by omega, h.codes, by omega, ?_, i, d.symbolLen.toNat - 1, hi, by omega, ?_, ?_⟩
  · show 1 ≤ vals d; omega
  · show vals d ≤ _; omega
  · show _ = vals d; rw [v]; exact u.trans z
  · show ct d.count _ ≠ 0; rw [h.each _ (by omega)]; exact h.last
  · show ct d.count _ ≠ 0; rw [h.each _ (by omega)]; exact ne
  · show ct d.count _ ≠ 0; rw [h.each _ (by omega)]; exact h.last
/-! ### The log of the table -/
theorem rem_nat {r o : Int64} {b : Nat} (e : r.toInt = b - o.toInt) (h0 : 0 ≤ o.toInt) (h1 : o.toInt + 2 ≤ b) (h2 : (b : Int) ≤ 255) : 1 ≤ (conv (r - 1) : UInt32).toNat ∧ (conv (r - 1) : UInt32).toNat ≤ 254 := by
  have q : (r - 1).toInt = r.toInt - 1 := by rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  rw [conv_count (by omega) (by omega)]; omega
theorem sym_nat {n : UInt16} (h1 : 2 ≤ (n.toNat : Int)) (h2 : (n.toNat : Int) ≤ 12) : 1 ≤ (conv (n - 1) : UInt32).toNat ∧ (conv (n - 1) : UInt32).toNat ≤ 11 := by
  rw [conv16_32, UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 (by show 1 ≤ _; omega))]; show 1 ≤ _ - 1 ∧ _ - 1 ≤ _; omega
theorem log_most {x y : UInt32} {k : Nat} (h : logOf x y) (h1 : 1 ≤ x.toNat) (h2 : x.toNat < 2 ^ k) : y.toNat < k := by
  rw [show y.toNat = if x = 0 then 4294967295 else Nat.log2 x.toNat from h, ite_eq_right (fun e => by subst e; exact absurd h1 (by decide))]; exact (Nat.log2_lt (by omega)).2 h2
theorem min_log {x y a b : UInt32} (hx : logOf x a) (hy : logOf y b) (x1 : 1 ≤ x.toNat ∧ x.toNat ≤ 254) (y1 : 1 ≤ y.toNat ∧ y.toNat ≤ 11) :
    (a + 1 < b + 2 → ((conv (a + 1) : UInt8).toNat : Int) ≤ 5) ∧ ((conv (b + 2) : UInt8).toNat : Int) ≤ 5 := by
  have p := log_most (k := 8) hx x1.1 (by omega)
  have q := log_most (k := 4) hy y1.1 (by omega)
  have p' : (a + 1).toNat = a.toNat + 1 := by rw [UInt32.toNat_add]; show (_ + 1) % 2 ^ 32 = _; omega
  have q' : (b + 2).toNat = b.toNat + 2 := by rw [UInt32.toNat_add]; show (_ + 2) % 2 ^ 32 = _; omega
  rw [UInt32.lt_iff_toNat_lt, conv32_8, conv32_8, p', q']; omega
/-! ### The steps, as `vcgen` says them -/
theorem never (h : gathered d src) (z : d.maxCount = 0) : False := by have := h.some; rw [z] at this; exact absurd this (by decide)
theorem no_error {x : Option Err} (h : ¬ x.isSome = true) : x = none := by cases x with | none => rfl | some e => exact absurd rfl h
theorem none_some : ¬ (none : Option Err).isSome = true := nofun
theorem incompressible : ¬ ErrIncompressible = none := nofun
theorem one_value : ¬ ErrUseRLE = none := nofun
theorem len_of (h : ¬ src.len ≤ 1) : 2 ≤ (src.data.size : Int) := by
  rw [Int64.le_iff_toInt_le, len_int, show (1 : Int64).toInt = 1 from rfl] at h; omega
theorem used_two (h : gathered d src) (n : ¬ d.maxCount = src.len) : ∃ i, i < d.symbolLen.toNat - 1 ∧ (nats src).count i ≠ 0 :=
  h.two fun e => n (Int64.toInt_inj.1 (by rw [e, len_int]))
theorem two_in (h : ¬ src.len ≤ 1) : Int64.toInt 0 + 2 ≤ (src.data.size : Int) := by have := len_of h; rw [show Int64.toInt 0 = 0 from rfl]; omega
theorem codes_of (h : gathered d src) (n : ¬ d.maxCount = src.len) : 2 ≤ (d.symbolLen.toNat : Int) ∧ (d.symbolLen.toNat : Int) ≤ 12 := by
  have := h.hist.codes; obtain ⟨i, hi, -⟩ := used_two h n; omega
/-- What `optimalTableLog` gives `normalizeCount`. -/
theorem begun (h : gathered d src) (n : ¬ d.maxCount = src.len) (s : (src.data.size : Int) ≤ 255) (u : unlogged { d with br := { b := src }, clearCount := true, maxCount := 0 } e)
    (l : (e.actualTableLog.toNat : Int) = 5 ∨ (e.actualTableLog.toNat : Int) = 6) : Hist e src ∧ tally e := by
  have hh : Hist e src := h.hist.to (e := e) (d := d) ⟨u.1, u.2.1, u.2.2.1⟩
  have b : e.br = { b := src } := u.2.2.2
  exact ⟨hh, hh.tally (by rw [u.1]; exact used_two (d := d) h n) l (by rw [b]) (by rw [b]; rfl) s⟩
/-- The reader still has the input. -/
theorem unlogged.input (u : unlogged { d with br := { b := src }, clearCount := true, maxCount := 0 } e) : eq e.br.b src := by
  have b : e.br = { b := src } := u.2.2.2
  show e.br.b = src; rw [b]
theorem uncounted.input (u : uncounted d e) (h : eq d.br.b src) : eq e.br.b src := by show e.br.b = src; rw [u.fields.2.2.2.1]; exact h
theorem not_short (h : src.len ≤ 1) (l : 1 < (src.data.size : Int)) : False := by
  have h := Int64.le_iff_toInt_le.1 h; rw [len_int, show Int64.toInt 1 = 1 from rfl] at h; omega
theorem not_long (h : 2147483647 < src.len) (l : (src.data.size : Int) ≤ 255) : False := by
  have h := Int64.lt_iff_toInt_lt.1 h; rw [len_int, show Int64.toInt 2147483647 = 2147483647 from rfl] at h; omega
theorem Hist.sizes (h : Hist d src) : (d.count.data.size : Int) = 256 ∧ (d.norm.data.size : Int) = 256 := by have := h.count; have := h.norm; omega
theorem byte_in {x : UInt8} {n : Nat} (h : (n : Int) = 256) : (conv x : Int64).toInt < (n : Int) := by have := x.toNat_lt; rw [conv8_i]; omega
theorem kept_sizes (t : tally d) (u : uncounted d e) : (e.count.data.size : Int) = 256 ∧ (e.norm.data.size : Int) = 256 := by have := (t.to u).1.nums; have := (t.to u).2.1; omega
/-! ### The probabilities -/
theorem pr_at {j : Nat} (hs : d.norm.data.size = 256) (hn : d.symbolLen.toNat ≤ 12) (hj : j < d.symbolLen.toNat) : (pr d).getD j 0 = pb d.norm j := by
  simp [pr, pb, List.getD_eq_getElem?_getD, hj, show j < d.norm.data.size by omega]
theorem pr_len (hs : d.norm.data.size = 256) (hn : d.symbolLen.toNat ≤ 12) : (pr d).length = d.symbolLen.toNat := by simp [pr]; omega
/-- Probabilities that `Compress` can go on with. -/
structure Ready (d : Scratch) (src : Slice UInt8) : Prop where
  count : (d.count.data.size : Int) = 256
  norm : (d.norm.data.size : Int) = 256
  valid : valid d
  weights : weights d
  two : two d
  known : known d src
  input : eq d.br.b src
theorem ready_shared (h : Hist d src) (t : tally d) (u : uncounted d e) (b : eq d.br.b src) (s : shared e) : Ready e src := by
  have t' := t.to u
  have u' := u.fields
  have n2 := t'.1.nums.1
  obtain ⟨-, n1, -, n4, n5, tl, i, j, ij, jn, ci, cj⟩ := t'
  have hl := pr_len n1 n4
  have s : Shared e.actualTableLog.toNat e.symbolLen.toNat (ct e.count) (pb e.norm) := s
  have nz (k : Nat) (hk : k < e.symbolLen.toNat) (c : ct e.count k ≠ 0) : (pr e).getD k 0 ≠ 0 := by rw [pr_at n1 n4 hk]; exact fun z => c ((s.1 k hk).1.1 z)
  have s' : Shared e.actualTableLog.toNat (pr e).length (ct e.count) fun j => (pr e).getD j 0 := by
    rw [hl]
    refine ⟨fun j hj => by dsimp only; rw [pr_at n1 n4 hj]; exact s.1 j hj, ?_⟩
    rw [← s.2]; exact upto_congr fun j hj => by dsimp only; rw [pr_at n1 n4 hj]
  refine ⟨by omega, by omega, ⟨n1, by omega, s'.valid (by omega)⟩, ⟨n4, by omega, ?_⟩, ⟨i, j, by omega, nz i (by omega) ci, nz j jn cj⟩, ?_, u.input b⟩
  · have := nz (e.symbolLen.toNat - 1) (by omega) tl
    rw [List.getD_eq_getElem?_getD] at this
    show (pr e).getLast?.getD 0 ≠ 0
    rw [List.getLast?_eq_getElem?, hl]; exact this
  · intro v hv
    have hv : v ∈ nats src := hv
    have b := h.below v hv
    have c : ct e.count v ≠ 0 := by
      have := h.each v b; unfold ct at this ⊢; rw [u'.2.2.1, this]; exact Nat.ne_of_gt (List.count_pos_iff.2 hv)
    have b : v < e.symbolLen.toNat := by rw [u'.1]; exact b
    show v < (pr e).length ∧ (pr e).getD v 0 ≠ 0
    exact ⟨by rw [hl]; exact b, nz v b c⟩
theorem Ready.to (h : Ready d src) (q : same d e) (c : counted d e) : Ready e src := by
  obtain ⟨a, b, n⟩ := q
  obtain ⟨c, r⟩ : e.count = d.count ∧ e.br = d.br := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [c]; exact h1, by rw [n]; exact h2, ?_, ?_, ?_, ?_, by rw [r]; exact h7⟩
  · unfold fencgo.valid at *; rw [a, b, n]; exact h3
  · unfold fencgo.weights at *; rw [a, b, n]; exact h4
  · unfold fencgo.two at *; rw [a, n]; exact h5
  · unfold fencgo.known at *; rw [a, n]; exact h6
/-! ### The header -/
theorem two_used {c : List Int} {i j : Nat} (ij : i < j) (hi : c.getD i 0 ≠ 0) (hj : c.getD j 0 ≠ 0) : 2 ≤ (c.filter (· ≠ 0)).length := by
  have len (k : Nat) (h : c.getD k 0 ≠ 0) : k < c.length := Nat.lt_of_not_le fun q => h (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none q]; rfl)
  have hk := len j hj
  have one (l : List Int) (k : Nat) (hl : l.getD k 0 ≠ 0) : 1 ≤ (l.filter (· ≠ 0)).length := by
    have hk : k < l.length := Nat.lt_of_not_le fun q => hl (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none q]; rfl)
    apply List.length_pos_of_mem (a := l[k])
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at hl
    exact List.mem_filter.2 ⟨List.getElem_mem hk, by simpa using hl⟩
  have a := one (c.take j) i (by rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ij, ← List.getD_eq_getElem?_getD]; exact hi)
  have b := one (c.drop j) 0 (by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, ← List.getD_eq_getElem?_getD]; exact hj)
  have := congrArg (fun l : List Int => (l.filter (· ≠ 0)).length) (List.take_append_drop j c)
  simp only [List.filter_append, List.length_append] at this
  omega
theorem nats_lt {s : Slice UInt8} : ∀ b ∈ nats s, b < 256 := fun b hb => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb; exact x.toNat_lt
theorem Ready.kept (h : Ready d src) (u : unwritten d e) : Ready e src := by have u : e = d := u; rw [u]; exact h
theorem written_of (h : Ready d src) (s : (src.data.size : Int) ≤ 255) (t : tabled e e.Out) (q : same e d) (o : eq d.Out e.Out) (c : coded d src out) : written src out := by
  intro small
  have o : d.Out = e.Out := o
  obtain ⟨l, e1, c1, c2⟩ := c
  obtain ⟨a, b, n⟩ := q
  obtain ⟨p, -⟩ := t
  rw [← a, ← b, ← n, ← o] at p
  have p : Zstd.Input.Probabilities (nats d.Out) d.actualTableLog.toNat (pr d) d.Out.data.size := p
  have e1 : nats out = nats d.Out ++ l := e1
  have lo : (nats out).length = out.data.size := by simp
  have ld : (nats d.Out).length = d.Out.data.size := by simp
  have dr : (nats out).drop d.Out.data.size = l := by rw [e1, ← ld, List.drop_left]
  obtain ⟨i, j, ij, hi, hj⟩ := h.two
  obtain ⟨w1, w2, w3⟩ := h.weights
  show Header (out.data.size :: nats out) (nats src)
  rw [← lo]
  refine Header.fse (L := d.actualTableLog.toNat) (c := pr d) (n := d.Out.data.size) (by omega) nats_lt (by simp; omega) (fun v hv => ?_) w2 (by simp [pr]; omega) ?_ (by rw [e1]; exact p.more) (by rw [dr]; exact c1) (by rw [dr]; exact c2)
  · have := (h.known v hv).1
    have x : (pr d).length ≤ d.symbolLen.toNat := by simp [pr]; omega
    have : v < (pr d).length := this
    omega
  · rcases Nat.lt_or_gt_of_ne ij with x | x
    · exact two_used x hi hj
    · exact two_used x hj hi
theorem tabled.small (t : tabled e e.Out) (o : eq d.Out e.Out) : (d.Out.data.size : Int) < 1073741824 := by have := t.2; rw [show d.Out = e.Out from o]; omega
end fencgo
