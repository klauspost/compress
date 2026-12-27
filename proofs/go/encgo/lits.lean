import encgo.header
import Bridge.Context
import Bridge.LiteralFacts
/-! The part of zstd's `encodeBlock` that writes the literals section. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
theorem blockEnc.minHuffLits.correct : blockEnc.minHuffLits.spec := by
  intro b
  vcgen [blockEnc.minHuffLits]
  all_goals s_ptr b
  all_goals decide
go_spec blockEnc.minHuffLits.correct
theorem blockEnc.setLitOptions.correct : blockEnc.setLitOptions.spec := by
  intro b s
  vcgen [blockEnc.setLitOptions]
  all_goals w_ptr s
  all_goals first | exact rfl | assumption | skip
go_spec blockEnc.setLitOptions.correct
/-- What huff0 has of a `Scratch` between two calls. -/
abbrev hd (d : huff0Scratch) : Held := (pk% d).held
section
variable {d e w s : huff0Scratch} {t : Option huff0Scratch} {l src out o : Slice UInt8} {four again single : Bool}
theorem ready_logs (h : huffReady d) (a : able e) (g : logs d e) : huffReady e := by
  refine ⟨a, ?_⟩
  have h := h.2
  show e.TableLog.toNat = 0 ∨ 5 ≤ e.TableLog.toNat ∧ e.TableLog.toNat ≤ 11
  have h : d.TableLog.toNat = 0 ∨ 5 ≤ d.TableLog.toNat ∧ d.TableLog.toNat ≤ 11 := h
  rcases g with g | ⟨-, g⟩
  · rw [g]; exact h
  · rw [g]; exact .inr ⟨by decide, by decide⟩
theorem ready_reuse {p : UInt8} {m : Int64} (h : huffReady d) : huffReady { d with Reuse := p } := ⟨⟨⟨h.1.1.prev, h.1.1.old, h.1.1.most, h.1.1.clean⟩, h.1.2⟩, h.2⟩
theorem ready_margin {m : Int64} (h : huffReady d) : huffReady { d with ReuseMargin := m } := h
theorem ready_alike (h : huffReady d) (a : alike d e) : huffReady e := by
  have a : (pk% e) = (pk% d) := a
  unfold huffReady; rw [a]; exact h
theorem dropped_again {b : Bool} (h : huffReady d) : dropped d d true b := ⟨h, rfl⟩
end
theorem blockEnc.dropUnwrittenTable.correct : blockEnc.dropUnwrittenTable.spec := by
  intro b s r
  rcases b with _ | b
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  vcgen [blockEnc.dropUnwrittenTable]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact (a! : huffReady _).1
    | exact ⟨a!, by subst_vars; rfl⟩
    | (subst_vars; exact dropped_again a!)
    | exact ⟨ready_logs a! a! a!, by rw [ite_eq_right a!, ite_eq_left a!]; exact (a! : restored _ _)⟩
    | exact ⟨ready_reuse (m := 0) a!, by rw [ite_eq_right a!, ite_eq_right a!]; rfl⟩
    | skip
go_spec blockEnc.dropUnwrittenTable.correct
local notation "INC" => "github.com/klauspost/compress/proofs/go/encgo.huff0ErrIncompressible"
local notation "RLE" => "github.com/klauspost/compress/proofs/go/encgo.huff0ErrUseRLE"
/-- What huff0 is given: the `Scratch` with the table that the decoder has. -/
structure Lent (s : huff0Scratch) (t : Option huff0Scratch) (v : blockEnc) (xb : Option blockEnc) (xs : Option huff0Scratch) : Prop where
  b : ∃ b, xb = some b ∧ b.highRatio = v.highRatio ∧ b.ultra = v.ultra ∧ b.last = v.last ∧ b.dictMargin = v.dictMargin ∧ b.seqMargin.toNat < 524288
  s : ∃ w, xs = some w ∧ huffReady w ∧ (hd s).standing (t.map fun s => (pk% s).held) = (hd w).standing none
section
variable {s w : huff0Scratch} {t r xs xs1 xs2 xs3 : Option huff0Scratch} {v : blockEnc} {xb : Option blockEnc} {l o out res : Slice UInt8} {raw again single : Bool} {err err1 err2 : Option Err} {huff : Int64}
theorem lent (rn : ¬r = none) (a : alike s (r.getD default)) (hs : huffReady s) (ht : ¬t = none → huffReady (t.getD default)) (m0 : 0 ≤ v.dictMargin.toInt) (m1 : v.dictMargin.toInt < 65536)
    (h : (t.isSome = true ∧ ∃ r_1, (((((¬r_1 = none ∧ ¬t = none) ∧ able (r_1.getD default)) ∧ transferred (r.getD default) (t.getD default) (r_1.getD default)) ∧ logs (r.getD default) (r_1.getD default)) ∧
          huffEqual (t.getD default) (t.getD default)) ∧ ∃ v_1, r_1 = some v_1 ∧ ∃ a, ({ v with seqMargin := 0 } : blockEnc) = a ∧ ∃ v_2, ({ v_1 with Reuse := 0 } : huff0Scratch) = v_2 ∧
          ∃ a_1, ({ v with seqMargin := 0 } : blockEnc) = a_1 ∧ ∃ v_3, ({ v with seqMargin := 0 } : blockEnc) = v_3 ∧ xb = some { v_3 with seqMargin := conv a_1.dictMargin * 8 } ∧ xs = some { v_2 with ReuseMargin := a.dictMargin }) ∨
        ¬t.isSome = true ∧ xb = some { v with seqMargin := 0 } ∧ xs = r) : Lent s t v xb xs := by
  rcases r with _ | r
  · exact absurd rfl rn
  have a : (pk% r) = (pk% s) := a
  have hr : huffReady r := ready_alike hs a
  rcases h with ⟨c, r1, ⟨⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, h3⟩, -⟩, v1, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · rcases t with _ | t
    · cases c
    have h2 : (pk% v1).held = (pk% r).held.transferred (pk% t).held := h2
    have p := congrArg Held.prev h2
    refine ⟨⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩, _, rfl, ready_margin (m := v.dictMargin) (ready_reuse (p := 0) (m := 0) (ready_logs hr h1 h3)), ?_⟩
    rotate_left
    · refine standing_moved (s := (pk% t).held) ?_ ?_
      · exact p
      · rfl
    show (conv v.dictMargin * 8 : UInt32).toNat < _
    rw [UInt32.toNat_mul, conv_count m0 (by omega)]; show _ * 8 % 2 ^ 32 < _; omega
  · rcases t with _ | t
    · exact ⟨⟨_, rfl, rfl, rfl, rfl, rfl, (by decide : 0 < 524288)⟩, _, rfl, hr, congrArg (fun x : Pk => x.held.standing none) a.symm⟩
    · exact absurd rfl c
/-- What a call says. -/
abbrev Calls (four : Bool) (w : huff0Scratch) (l : Slice UInt8) (a : Slice UInt8) (a_1 : Bool) (a_2 : Option Err) (b : Option huff0Scratch) : Prop :=
  (((¬b = none ∧ able (b.getD default)) ∧ logs w (b.getD default)) ∧ encgo.eq l l) ∧ (a_2 = none → packs four w (b.getD default) l a a_1) ∧ (Err.isSentinel a_2 RLE = true → uniform four w (b.getD default) l) ∧
    (Err.isSentinel a_2 INC = true → hard four w (b.getD default) l) ∧ ((¬a_2 = none ∧ ¬Err.isSentinel a_2 RLE = true) ∧ ¬Err.isSentinel a_2 INC = true → refuses four w (b.getD default) l)
/-- What the call leaves: literals that are compressed, the one byte that all of them are, or nothing. -/
inductive Called (w : huff0Scratch) (l : Slice UInt8) : Option huff0Scratch → Option Err → Slice UInt8 → Bool → Bool → Prop
  | packed {e out again single} : huffReady e → packs (!single) w e l out again → 0 < l.data.size → (single = true → l.data.size < 1024) → Called w l (some e) none out again single
  | rle {e err out again single} : Err.isSentinel err RLE = true → ¬Err.isSentinel err INC = true → huffReady e → uniform (!single) w e l → 0 < l.data.size → Called w l (some e) err out again single
  | raw {e err out again single} : Err.isSentinel err INC = true → huffReady e → Stays (hd w) (hd e) → Called w l (some e) err out again single
theorem called_of {xb : Option huff0Scratch} (hw : huffReady w) (z : (l.data.size : Int) ≤ 131072) (p : 0 < l.data.size) (q : single = true → l.data.size < 1024) (h : Calls (!single) w l out again err xb) : Called w l xb err out again single := by
  obtain ⟨⟨⟨⟨n, a⟩, g⟩, -⟩, h1, h2, h3, h4⟩ := h
  rcases xb with _ | e
  · exact absurd rfl n
  have a := ready_logs hw a g
  by_cases c1 : err = none
  · subst c1; exact .packed a (h1 rfl) p q
  by_cases c2 : Err.isSentinel err INC = true
  · have k : Packs _ _ _ (hd w) (hd e) .incompressible := h3 c2
    exact .raw c2 a (.left k.2.1 k.2.2)
  by_cases c3 : Err.isSentinel err RLE = true
  · exact .rle c3 c2 a (h2 c3) p
  have k : Packs _ _ _ (hd w) (hd e) .refused := h4 ⟨⟨c1, c3⟩, c2⟩
  have k := k.2.2.1
  rw [List.length_map, Array.length_toList] at k
  have hw : w.TableLog.toNat = 0 ∨ 5 ≤ w.TableLog.toNat ∧ w.TableLog.toNat ≤ 11 := hw.2
  have k : 2 ^ 18 ≤ l.data.size ∨ w.TableLog.toNat ≠ 0 ∧ (w.TableLog.toNat < 5 ∨ 11 < w.TableLog.toNat) := k
  omega
theorem called {α β : Type} (g : Lent s t v xb xs) (z : (l.data.size : Int) ≤ 131072)
    (h : ((decide (1024 ≤ l.len) && !raw) = true ∧ ∃ a a_1 a_2 b, Calls true (xs.getD default) l a a_1 a_2 b ∧ ∃ _ : α, xs1 = b ∧ err = a_2 ∧ out = a ∧ again = a_1 ∧ single = false) ∨
      ¬(decide (1024 ≤ l.len) && !raw) = true ∧ ∃ a : Int64, ((¬xb = none ∧ 6 ≤ a.toInt) ∧ a.toInt ≤ 17) ∧
        (((decide (a ≤ l.len) && !raw) = true ∧ ∃ a a_1 a_2 b, Calls false (xs.getD default) l a a_1 a_2 b ∧ ∃ _ : β, xs1 = b ∧ err = a_2 ∧ out = a ∧ again = a_1 ∧ single = true) ∨
          ¬(decide (a ≤ l.len) && !raw) = true ∧ xs1 = xs ∧ err = huff0ErrIncompressible ∧ out = default ∧ again = false ∧ single = false)) : Called (xs.getD default) l xs1 err out again single := by
  obtain ⟨w, rfl, hw, -⟩ := g.s
  rcases h with ⟨c, a, a1, a2, b, h, -, rfl, rfl, rfl, rfl, rfl⟩ | ⟨c, m, k, ⟨c', a, a1, a2, b, h, -, rfl, rfl, rfl, rfl, rfl⟩ | ⟨c', rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, len_int] at c
    have c : (1024 : Int) ≤ l.data.size ∧ _ := c
    exact called_of hw z (by omega) nofun h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, len_int] at c c'
    refine called_of hw z (by omega) (fun _ => ?_) h
    have c : ¬((1024 : Int) ≤ l.data.size ∧ _) := c
    exact Nat.lt_of_not_le fun q => c ⟨by omega, c'.2⟩
  · exact .raw (by decide) hw (.refl _)
/-- What is left when the section is written: compressed literals only if that is smaller, by `k` bytes more or less. -/
inductive Ended (k : Nat) (w : huff0Scratch) (l : Slice UInt8) (fresh : Bool) : Option huff0Scratch → Option Err → Slice UInt8 → Bool → Bool → Prop
  | packed {e out again single} : huffReady e → packs (!single) w e l out again → fresh = !again → 0 < l.data.size → (single = true → l.data.size < 1024) → out.data.size + packLen l.data.size out.data.size + k ≤ l.data.size + 2 →
      Ended k w l fresh (some e) none out again single
  | rle {e err out again single} : Err.isSentinel err RLE = true → ¬Err.isSentinel err INC = true → huffReady e → uniform (!single) w e l → 0 < l.data.size → Stays (hd w) (if fresh then (hd e).restored else hd e) → Ended k w l fresh (some e) err out again single
  | raw {e err out again single} : Err.isSentinel err INC = true → huffReady e → Stays (hd w) (hd e) → Stays (hd w) (if fresh then (hd e).restored else hd e) → Ended k w l fresh (some e) err out again single
theorem not_none {id : String} (h : Err.isSentinel err id = true) : err.isNone = false := by
  cases err with
  | none => cases h
  | some _ => rfl
theorem packs_less {e : huff0Scratch} {four : Bool} (p : packs four w e l out again) : out.data.size < l.data.size := by
  have p : Packed _ _ _ (hd w) (hd e) (.packed _ _ _ again) := p.2.2
  have : (out.data.toList.map (·.toNat)).length < (l.data.toList.map (·.toNat)).length := by
    cases again with
    | false => exact p.2.1
    | true => exact p.2.2.1
  simpa using this
/-- What is not compressed stays as it is. -/
theorem Called.other {k : Nat} (c : Called w l xs err out again single) (n : err.isNone = false) : Ended k w l (err.isNone && !again) xs err out again single := by
  cases c with
  | packed => cases n
  | raw i r y => rw [n]; exact .raw i r y y
  | rle i j r u p =>
    rw [n]
    have k : Packs _ _ _ (hd _) (hd _) .rle := u
    exact .rle i j r u p (.left k.2.1 k.2.2.2)
/-- What `dropUnwrittenTable` leaves. -/
theorem ended_dropped {k : Nat} {e e6 : huff0Scratch} {high : Bool} (p : packs (!single) w e l out again) (h6 : dropped e e6 again high) : Ended k w l (!again) (some e6) huff0ErrIncompressible out again single := by
  have h6' : hd e6 = if again = true then hd e else if high = true then (hd e).restored else { hd e with reuse := .none } := h6.2
  have p' : Packs _ _ _ (hd w) (hd e) (.packed _ _ _ again) := p
  cases again with
  | true =>
    have y : Stays (hd w) (hd e6) := p'.2.2.stays_again (by rw [h6']; rfl)
    exact .raw (by decide) h6.1 y y
  | false =>
    have p1 : Packed _ _ _ (hd w) (hd e) (.packed _ _ _ false) := p'.2.2
    have y : Stays (hd w) (hd e6) ∧ Stays (hd w) (hd e6).restored := by
      rw [h6', if_neg (by decide)]
      split
      · rw [restored_twice]; exact ⟨p1.stays_back p1.2.2.2.2.2.2.1 rfl, p1.stays_back p1.2.2.2.2.2.2.1 rfl⟩
      · refine ⟨.empty rfl, .empty ?_⟩
        unfold Held.restored; split <;> rfl
    exact .raw (by decide) h6.1 y.1 y.2
theorem ended (g : Lent s t v xb xs) (c : Called (xs.getD default) l xs1 err1 out again single) (z : (l.data.size : Int) ≤ 131072)
    (h : ((err1.isNone && decide (l.len < out.len + 5)) = true ∧ ∃ r_4 : Option literalsHeader, (¬r_4 = none ∧ rawSized 0 (r_4.getD default) l.len) ∧ ∃ a, long (r_4.getD default) a ∧
          ∃ r_5 : Option literalsHeader, (¬r_5 = none ∧ packSized (r_4.getD default) (r_5.getD default) out.len l.len single) ∧ ∃ a_1, long (r_5.getD default) a_1 ∧
            ((l.len + a ≤ out.len + a_1 ∧ ∃ r_6, ((¬xb = none ∧ ¬r_6 = none) ∧ dropped (xs1.getD default) (r_6.getD default) again (xb.getD default).highRatio) ∧ xs2 = r_6 ∧ err2 = huff0ErrIncompressible) ∨
              ¬l.len + a ≤ out.len + a_1 ∧ xs2 = xs1 ∧ err2 = err1)) ∨
      ¬(err1.isNone && decide (l.len < out.len + 5)) = true ∧ xs2 = xs1 ∧ err2 = err1) : Ended 0 (xs.getD default) l (err1.isNone && !again) xs2 err2 out again single := by
  cases c with
  | raw i r y =>
    obtain ⟨-, rfl, rfl⟩ := h.resolve_left (by simp [not_none i])
    exact Called.other (.raw i r y) (not_none i)
  | rle i j r u p =>
    obtain ⟨-, rfl, rfl⟩ := h.resolve_left (by simp [not_none i])
    exact Called.other (.rle i j r u p) (not_none i)
  | @packed e _ _ _ r p q m =>
    have b := packs_less p
    have lo : l.len.toInt = l.data.size := len_int _
    have oo : out.len.toInt = out.data.size := len_int _
    have o5 : (out.len + 5).toInt = out.data.size + 5 := by rw [add_ok (by rw [oo]; show _ ∧ _ ∧ _ ≤ (5 : Int) ∧ (5 : Int) < _; omega), oo]; rfl
    have bd := packLen_bounds (n := l.data.size) (size := out.data.size)
    show Ended _ _ _ (!again) _ _ _ _ _
    rcases h with ⟨-, r4, ⟨-, h4⟩, a, la, r5, ⟨-, h5⟩, a1, la1, h⟩ | ⟨c, rfl, rfl⟩
    · have la : a.toInt = (((r4.getD default).toNat / 2 ^ 60 : Nat) : Int) := la
      have la1 : a1.toInt = (((r5.getD default).toNat / 2 ^ 60 : Nat) : Int) := la1
      have k5 : (r5.getD default).toNat / 2 ^ 60 = packLen l.len.toInt.toNat out.len.toInt.toNat := h5.2.1
      rw [lo, oo] at k5
      have k5 : (r5.getD default).toNat / 2 ^ 60 = packLen l.data.size out.data.size := k5
      have k4 := h4.2.1; have k4' := h4.2.2.1
      rw [Int64.le_iff_toInt_le, add_ok (by rw [lo]; omega), add_ok (by rw [oo]; omega), lo, oo] at h
      rcases h with ⟨c, r6, ⟨⟨-, n6⟩, h6⟩, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · rcases xs2 with _ | e6
        · exact absurd rfl n6
        exact ended_dropped p h6
      · exact .packed r p rfl q m (by omega)
    · refine .packed r p rfl q m ?_
      have c : ¬ l.len < out.len + 5 := fun x => c (by show (true && decide _) = true; rw [decide_eq_true x]; rfl)
      rw [Int64.lt_iff_toInt_lt, lo, o5] at c; omega
/-- The bytes of a header and of what stands behind it. -/
theorem sect_of {a : Slice UInt8} {h : literalsHeader} (f : follows o a h) (sz : res.data.size = a.data.size + out.data.size) (e : ∀ k : Nat, res.data[k]! = if k < a.data.size then a.data[k]! else out.data[k - a.data.size]!) :
    fencgo.nats res = fencgo.nats o ++ (le (h.toNat / 2 ^ 60) h.toNat ++ fencgo.nats out) := by
  have f : fencgo.nats a = _ := f
  rw [fencgo.append_nats sz e, f, List.append_assoc]
theorem size_of_nats {a b : Slice UInt8} {x y : List Nat} (h : fencgo.nats a = fencgo.nats b ++ (x ++ y)) : a.data.size = b.data.size + (x.length + y.length) := by
  have := congrArg List.length h; simpa using this
theorem kind_mod {h : literalsHeader} {t : literalsBlockType} (k : kind 0 h t) (l : t.toNat < 4) : h.toNat % 4 = t.toNat := by
  have k : h.toNat = 0 / 4 * 4 + t.toNat := k
  omega
theorem head_of {l : Slice UInt8} (p : 0 < l.data.size) : (fencgo.nats l).head? = some (l.data[0]!).toNat := by
  rw [List.head?_eq_getElem?, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem p, getElem!_pos l.data 0 p]; rfl
theorem sectioned {α : Type} {lh : literalsHeader} {fresh : Bool} (g : Lent s t v xb xs) (e : Ended 0 (xs.getD default) l fresh xs2 err2 out again single) (z : (l.data.size : Int) ≤ 131072)
    (h : (Err.isSentinel err2 INC = true ∧ ∃ r_7 : Option literalsHeader, (¬r_7 = none ∧ kind 0 (r_7.getD default) 0) ∧ ∃ r_8 : Option literalsHeader, (¬r_8 = none ∧ rawSized (r_7.getD default) (r_8.getD default) l.len) ∧
          ∃ a, follows o a (r_8.getD default) ∧ ∃ a_1 : Slice UInt8, (a_1.data.size = a.data.size + l.data.size ∧ ∀ k : Nat, a_1.data[k]! = if k < a.data.size then a.data[k]! else l.data[k - a.data.size]!) ∧
            xs3 = xs2 ∧ res = a_1 ∧ lh = r_8.getD default) ∨
      ¬Err.isSentinel err2 INC = true ∧ ((Err.isSentinel err2 RLE = true ∧ ∃ r_9 : Option literalsHeader, (¬r_9 = none ∧ kind 0 (r_9.getD default) 1) ∧
            ∃ r_10 : Option literalsHeader, (¬r_10 = none ∧ rawSized (r_9.getD default) (r_10.getD default) l.len) ∧ ∃ a, follows o a (r_10.getD default) ∧
              ∃ (a_1 : UInt8) (a_2 : Slice UInt8), (a_2.data.size = a.data.size + 1 ∧ ∀ k : Nat, a_2.data[k]! = if k = a.data.size then l.data[(Int64.toInt 0).toNat]! else a.data[k]!) ∧
                xs3 = xs2 ∧ res = a_2 ∧ lh = r_10.getD default) ∨
          ¬Err.isSentinel err2 RLE = true ∧ err2.isNone = true ∧ ∃ (_ : α) (x : literalsHeader),
            ((again = true ∧ ∃ r_11 : Option literalsHeader, (¬r_11 = none ∧ kind 0 (r_11.getD default) 3) ∧ x = r_11.getD default) ∨
                ¬again = true ∧ ∃ r_11 : Option literalsHeader, (¬r_11 = none ∧ kind 0 (r_11.getD default) 2) ∧ x = r_11.getD default) ∧
              ∃ r_13 : Option literalsHeader, (¬r_13 = none ∧ packSized x (r_13.getD default) out.len l.len single) ∧ ∃ a, follows o a (r_13.getD default) ∧
                ∃ a_1 : Slice UInt8, (a_1.data.size = a.data.size + out.data.size ∧ ∀ k : Nat, a_1.data[k]! = if k < a.data.size then a.data[k]! else out.data[k - a.data.size]!) ∧
                  ∃ v, xs2 = some v ∧ xs3 = some { v with Reuse := 0 } ∧ res = a_1 ∧ lh = r_13.getD default)) :
    ∃ e, xs3 = some e ∧ huffReady e ∧ littered s t e l o res ∧ undone s t e fresh ∧ (res.data.size : Int) ≤ o.data.size + l.data.size + 3 ∧ (o.data.size : Int) ≤ res.data.size ∧ (err2.isNone = true → 0 < (l.data.size : Int)) := by
  obtain ⟨w, rfl, -, st⟩ := g.s
  have ln : (fencgo.nats l).length = l.len.toInt.toNat := by rw [len_int]; simp
  have lo : (fencgo.nats out).length = out.len.toInt.toNat := by rw [len_int]; simp
  cases e with
  | raw i r y u =>
    obtain ⟨-, r7, ⟨-, k⟩, r8, ⟨-, q⟩, a, f, a1, ⟨sz, e⟩, rfl, rfl, -⟩ := h.resolve_right fun x => x.1 i
    have b := sect_of f sz e
    have q1 := q.1
    rw [kind_mod k (by decide), ← ln] at q1
    have n := size_of_nats b
    rw [le_length, List.length_map, Array.length_toList] at n
    have q3 := q.2.2.1
    exact ⟨_, rfl, r, ⟨_, b, .of st (y.raw q1)⟩, .of st u, by omega, by omega, fun x => absurd x (by rw [not_none i]; nofun)⟩
  | rle i j r m p u =>
    obtain ⟨-, r7, ⟨-, k⟩, r8, ⟨-, q⟩, a, f, a0, a1, ⟨sz, e⟩, rfl, rfl, -⟩ := (h.resolve_left fun x => j x.1).2.resolve_right fun x => x.1 i
    have f : fencgo.nats a = _ := f
    have b := fencgo.push_nats sz e
    rw [f, List.append_assoc] at b
    have q1 := q.1
    rw [kind_mod k (by decide), ← ln] at q1
    have m : Packs _ _ _ (hd w) (hd _) .rle := m
    have n := size_of_nats b
    rw [le_length] at n
    have n : res.data.size = o.data.size + (_ + 1) := n
    have q3 := q.2.2.1
    exact ⟨_, rfl, r, ⟨_, b, .of st (Stays.rle (.left m.2.1 m.2.2.2) (by rw [List.length_map, Array.length_toList]; exact p) q1 m.2.2.1 (head_of p))⟩, .of st u, by omega, by omega, fun x => absurd x (by rw [not_none i]; nofun)⟩
  | packed r p c z1 z2 b1 =>
    obtain ⟨-, -, -, x, k, r13, ⟨-, q⟩, a, f, a1, ⟨sz, e⟩, v1, x1, rfl, rfl, -⟩ := (h.resolve_left fun x => absurd x.1 (by decide)).2.resolve_left fun x => absurd x.1 (by decide)
    cases x1
    have b := sect_of f sz e
    have n := size_of_nats b
    have q2 := q.2.1
    rw [len_int, len_int] at q2
    have q2 : _ = packLen l.data.size out.data.size := q2
    rw [le_length, List.length_map, Array.length_toList, q2] at n
    have q1 := q.1
    rw [← ln, ← lo] at q1
    have p : Packs _ _ _ (hd w) (hd _) (.packed _ _ _ again) := p
    refine ⟨_, rfl, ready_reuse (m := 0) r, ⟨_, b, .of st ?_⟩, .of st ?_, by omega, by omega, fun _ => by omega⟩
    · rcases k with ⟨rfl, r11, ⟨-, k⟩, rfl⟩ | ⟨c', r11, ⟨-, k⟩, rfl⟩
      · rw [kind_mod k (by decide)] at q1
        exact p.2.2.again q1 rfl rfl
      · cases again
        · rw [kind_mod k (by decide)] at q1
          exact p.2.2.fresh q1 rfl rfl
        · exact absurd rfl c'
    · subst c
      cases again
      · exact p.2.2.stays_back p.2.2.2.2.2.2.2.2.1 rfl
      · exact p.2.2.stays_again rfl
end
/-- What the output of a header needs. -/
theorem raw_counted {h h' : literalsHeader} {n : Int64} (r : rawSized h h' n) : counted h' := ⟨r.2.1, by have := r.2.2.1; omega⟩
theorem pack_counted {h h' : literalsHeader} {c n : Int64} {b : Bool} (r : packSized h h' c n b) : counted h' := by
  have b := packLen_bounds (n := n.toInt.toNat) (size := c.toInt.toNat)
  have r := r.2.1
  exact ⟨by omega, by omega⟩
section
variable {s w : huff0Scratch} {t xs xs1 xs2 : Option huff0Scratch} {v : blockEnc} {xb : Option blockEnc} {l out : Slice UInt8} {raw again single fresh : Bool} {err : Option Err}
theorem Lent.facts (g : Lent s t v xb xs) : (¬xb = none ∧ (xb.getD default).highRatio = v.highRatio ∧ (xb.getD default).ultra = v.ultra ∧ (xb.getD default).last = v.last ∧ (xb.getD default).dictMargin = v.dictMargin ∧ ((xb.getD default).seqMargin.toNat : Int) < 524288) ∧
    ¬xs = none ∧ huffReady (xs.getD default) := by
  obtain ⟨⟨b, rfl, h1, h2, h0, h3, h4⟩, w, rfl, h5, -⟩ := g
  exact ⟨⟨nofun, h1, h2, h0, h3, Int.ofNat_lt.2 h4⟩, nofun, h5⟩
theorem Called.facts (c : Called w l xs err out again single) : ¬xs = none ∧ huffReady (xs.getD default) ∧ (err.isNone = true → (0 : Int) < l.data.size ∧ (out.data.size : Int) < l.data.size ∧ (single = true → (l.data.size : Int) < 1024)) := by
  cases c with
  | packed r p a b => exact ⟨nofun, r, fun _ => ⟨by omega, by have := packs_less p; omega, fun x => by have := b x; omega⟩⟩
  | rle i _ r => exact ⟨nofun, r, fun x => absurd x (by rw [not_none i]; nofun)⟩
  | raw i r => exact ⟨nofun, r, fun x => absurd x (by rw [not_none i]; nofun)⟩
theorem Ended.facts {k : Nat} (e : Ended k w l fresh xs err out again single) : ¬xs = none ∧ huffReady (xs.getD default) ∧ (Err.isSentinel err INC = true ∨ (0 : Int) < l.data.size ∧ (Err.isSentinel err RLE = true ∨ err.isNone = true ∧ (out.data.size : Int) < l.data.size ∧ (single = true → (l.data.size : Int) < 1024))) := by
  cases e with
  | packed r p _ a b => exact ⟨nofun, r, .inr ⟨by omega, .inr ⟨rfl, by have := packs_less p; omega, fun x => by have := b x; omega⟩⟩⟩
  | rle i _ r _ a => exact ⟨nofun, r, .inr ⟨by omega, .inl i⟩⟩
  | raw i r => exact ⟨nofun, r, .inl i⟩
theorem many_lits (h : (decide (1024 ≤ l.len) && !raw) = true) : (0 : Int) < l.data.size := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, len_int] at h
  have h : (1024 : Int) ≤ l.data.size ∧ _ := h
  omega
theorem some_lits {a : Int64} (m : 6 ≤ a.toInt) (h : (decide (a ≤ l.len) && !raw) = true) : (0 : Int) < l.data.size := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, len_int] at h
  omega
theorem close_none {a : Bool} (h : (err.isNone && a) = true) : err.isNone = true := (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1
theorem follows_size {o a : Slice UInt8} {h : literalsHeader} (f : follows o a h) (c : counted h) : (a.data.size : Int) ≤ o.data.size + 5 := by
  have f := congrArg List.length f
  rw [List.length_append, le_length, List.length_map, List.length_map, Array.length_toList, Array.length_toList] at f
  have := c.2; omega
theorem short_of (a : (out.data.size : Int) < l.data.size) (b : single = true → (l.data.size : Int) < 1024) : short out.len l.len single := fun x => by
  have b := b x
  rw [len_int, len_int]; omega
theorem there (h : t.isSome = true) : ¬t = none := by rintro rfl; cases h
theorem huff_of {o res : Slice UInt8} {x : Int64} (h : err.isNone = true ∧ x = res.len - o.len ∨ ¬err.isNone = true ∧ x = 0) (z : (l.data.size : Int) ≤ 131072) (n : (o.data.size : Int) < 68719476736)
    (a : (res.data.size : Int) ≤ o.data.size + l.data.size + 3) (b : (o.data.size : Int) ≤ res.data.size) (c : err.isNone = true → 0 < (l.data.size : Int)) :
    0 ≤ x.toInt ∧ (0 < x.toInt → 0 < (l.data.size : Int) ∧ x.toInt = (res.data.size : Int) - o.data.size) := by
  rcases h with ⟨h, rfl⟩ | ⟨-, rfl⟩
  · have e : (res.len - o.len).toInt = (res.data.size : Int) - o.data.size := by rw [sub_ok (by rw [len_int, len_int]; omega), len_int, len_int]
    exact ⟨by omega, fun _ => ⟨c h, e⟩⟩
  · exact ⟨by decide, fun x => absurd x (by decide)⟩
end
theorem blockEnc.encodeLiterals.correct : blockEnc.encodeLiterals.spec := by
  intro b o l raw s t
  rcases b with _ | b
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  vcgen +jp [blockEnc.encodeLiterals]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals (try exact absurd (a! : (none : Option Err).isSome = true) (by decide))
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals (try (z_fact g := lent))
    all_goals (try (z_fact c := called g))
    all_goals (try (z_fact e := ended g c))
    all_goals (try (z_fact f := sectioned g e))
    all_goals (try (obtain ⟨⟨g1, g2, g3, g0, g4, g5⟩, g6, g7⟩ := g.facts))
    all_goals (try (obtain ⟨c1, c2, c3⟩ := c.facts))
    all_goals (try (obtain ⟨e1, e2, e3⟩ := e.facts))
    all_goals (try (obtain ⟨f0, rfl, f1, f2, f3, f4, f5, f6⟩ := f))
    all_goals have ln := len_int l
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals (try (z_fact m1 := many_lits))
    all_goals (try (z_fact m2 := some_lits))
    all_goals (try (z_fact m3 := close_none))
    all_goals (try (z_fact m4 := raw_counted))
    all_goals (try (z_fact m5 := pack_counted))
    all_goals (try (z_fact m6 := follows_size))
    all_goals (try (z_fact m7 := there))
    all_goals (try (z_fact m8 := huff_of))
    all_goals (try (have c4 := c3 m3))
    all_goals (try (have e4 := e3.resolve_left a!))
    all_goals (try (have e5 := e4.2.resolve_left a!))
    all_goals (first
      | with_reducible assumption
      | exact rfl
      | omega
      | (rw [g2]; done) | (rw [g3]; done) | (rw [g0]; done) | (rw [g4]; done)
      | (rw [len_int]; omega)
      | exact short_of c4.2.1 c4.2.2
      | exact short_of e5.2.1 e5.2.2
      | exact absurd e5.1 a!
      | exact Option.some_ne_none _
      | exact f1
      | exact f2
      | exact f3
      | exact (ready_alike a! a!).1
      | exact (a! : _ → huffReady _) m7 |>.1
      | exact c2.1
      | exact g7.1
      | skip)
go_spec blockEnc.encodeLiterals.correct
end encgo
