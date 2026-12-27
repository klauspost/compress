import encgo.lits
import Bridge.BlockFacts
/-! The blocks of zstd's `encodeLits`, `encodeRawTo` and `encodeRLE`, which have no sequences. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
section
variable {h1 h2 h3 h4 : blockHeader} {b : Bool} {n m : UInt32} {t : blockType} {o a res : Slice UInt8} {l : Slice UInt8}
theorem bit_lt : b.toNat < 2 := by cases b <;> decide
theorem top_is (x1 : lastSet 0 h1 b) (x2 : sizeSet h1 h2 n) (x3 : typeSet h2 h3 t) (hn : n.toNat < 2 ^ 21) (ht : t.toNat < 4) : h3.toNat = b.toNat + 2 * t.toNat + 8 * n.toNat := by
  have x1 := x1 0 0 0 (by decide) (by decide) (by decide) rfl
  have x2 := x2 b.toNat 0 0 bit_lt (by decide) (by decide) x1
  exact x3 b.toNat 0 n.toNat bit_lt (by decide) hn x2
theorem top_sized (x : h3.toNat = b.toNat + 2 * t.toNat + 8 * n.toNat) (hn : n.toNat < 2 ^ 21) (ht : t.toNat < 4) (y : sizeSet h3 h4 m) : h4.toNat = b.toNat + 2 * t.toNat + 8 * m.toNat :=
  y b.toNat t.toNat n.toNat bit_lt ht hn x
theorem raw_block (f : behind o a h3) (e : h3.toNat = b.toNat + 2 * (0 : UInt8).toNat + 8 * n.toNat) (z : n.toNat = l.data.size) (sz : res.data.size = a.data.size + l.data.size)
    (g : ∀ k : Nat, res.data[k]! = if k < a.data.size then a.data[k]! else l.data[k - a.data.size]!) : copied b l o res := by
  have f : fencgo.nats a = _ := f
  show fencgo.nats res = _
  rw [fencgo.append_nats sz g, f, e, z, List.append_assoc]; rfl
theorem rle_block {v : UInt8} (f : behind o a h3) (e : h3.toNat = b.toNat + 2 * (1 : UInt8).toNat + 8 * n.toNat) (sz : res.data.size = a.data.size + 1)
    (g : ∀ k : Nat, res.data[k]! = if k = a.data.size then v else a.data[k]!) : repeated b v n o res := by
  have f : fencgo.nats a = _ := f
  show fencgo.nats res = _
  rw [fencgo.push_nats sz g, f, e, List.append_assoc]; rfl
end
local notation "INC" => "github.com/klauspost/compress/proofs/go/encgo.huff0ErrIncompressible"
local notation "RLE" => "github.com/klauspost/compress/proofs/go/encgo.huff0ErrUseRLE"
theorem conv_len {l : Slice UInt8} (z : l.data.size < 2 ^ 21) : (conv l.len : UInt32).toNat = l.data.size := by
  rw [conv_count (by rw [len_int]; omega) (by rw [len_int]; omega), len_int]; rfl
section
variable {s w e : huff0Scratch} {t r xs xs1 xs2 : Option huff0Scratch} {b : Bool} {vb : blockEnc} {l o a out res a1 a2 a3 : Slice UInt8} {raw again single used fresh : Bool} {err err1 err2 : Option Err} {n : UInt32} {k : Nat} {h1 h2 h3 h4 : blockHeader}
/-- What huff0 is given, and if that has the table of the dictionary now. -/
structure Took (s : huff0Scratch) (t : Option huff0Scratch) (xs : Option huff0Scratch) (used : Bool) : Prop where
  s : ∃ w, xs = some w ∧ huffReady w ∧ (hd s).standing (t.map fun s => (pk% s).held) = (hd w).standing none
  t : (if used then none else t.map fun s => (pk% s).held) = none
theorem took (rn : ¬r = none) (a : alike s (r.getD default)) (hs : huffReady s) (ht : ¬t = none → huffReady (t.getD default))
    (h : (t.isSome = true ∧ ∃ r_4, (((((¬r_4 = none ∧ ¬t = none) ∧ able (r_4.getD default)) ∧ transferred (r.getD default) (t.getD default) (r_4.getD default)) ∧ logs (r.getD default) (r_4.getD default)) ∧
          huffEqual (t.getD default) (t.getD default)) ∧ ∃ v, r_4 = some v ∧ ∃ a, vb = a ∧ ∃ v_1, ({ v with Reuse := 0 } : huff0Scratch) = v_1 ∧ xs = some { v_1 with ReuseMargin := a.dictMargin } ∧ used = true) ∨
        ¬t.isSome = true ∧ xs = r ∧ used = false) : Took s t xs used := by
  rcases r with _ | r
  · exact absurd rfl rn
  have a : (pk% r) = (pk% s) := a
  have hr : huffReady r := ready_alike hs a
  rcases h with ⟨c, r1, ⟨⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, h3⟩, -⟩, v1, rfl, _, rfl, _, rfl, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · rcases t with _ | t
    · cases c
    have h2 : (pk% v1).held = (pk% r).held.transferred (pk% t).held := h2
    have p := congrArg Held.prev h2
    refine ⟨⟨_, rfl, ready_margin (m := vb.dictMargin) (ready_reuse (p := 0) (m := 0) (ready_logs hr h1 h3)), ?_⟩, rfl⟩
    refine standing_moved (s := (pk% t).held) ?_ ?_
    · exact p
    · rfl
  · rcases t with _ | t
    · exact ⟨⟨_, rfl, hr, congrArg (fun x : Pk => x.held.standing none) a.symm⟩, rfl⟩
    · exact absurd rfl c
theorem Took.facts (g : Took s t xs used) : ¬xs = none ∧ able (xs.getD default) := by
  obtain ⟨w, rfl, h, -⟩ := g.s
  exact ⟨nofun, h.1⟩
theorem packed_or {α β : Type} (g : Took s t xs used) (z : (l.data.size : Int) ≤ 131072)
    (h : (1024 ≤ l.len ∧ ∃ a a_1 a_2 b, Calls true (xs.getD default) l a a_1 a_2 b ∧ ∃ _ : α, xs1 = b ∧ out = a ∧ again = a_1 ∧ single = false ∧ err = a_2) ∨
      ¬1024 ≤ l.len ∧ ∃ a : Int64, (6 ≤ a.toInt ∧ a.toInt ≤ 17) ∧
        ((a ≤ l.len ∧ ∃ a a_1 a_2 b, Calls false (xs.getD default) l a a_1 a_2 b ∧ ∃ _ : β, xs1 = b ∧ out = a ∧ again = a_1 ∧ single = true ∧ err = a_2) ∨
          ¬a ≤ l.len ∧ xs1 = xs ∧ out = default ∧ again = false ∧ single = false ∧ err = huff0ErrIncompressible)) : Called (xs.getD default) l xs1 err out again single := by
  obtain ⟨w, rfl, hw, -⟩ := g.s
  rcases h with ⟨c, a, a1, a2, b, h, -, rfl, rfl, rfl, rfl, rfl⟩ | ⟨c, m, k, ⟨c', a, a1, a2, b, h, -, rfl, rfl, rfl, rfl, rfl⟩ | ⟨c', rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [Int64.le_iff_toInt_le, len_int] at c
    have c : (1024 : Int) ≤ l.data.size := c
    exact called_of hw z (by omega) nofun h
  · rw [Int64.le_iff_toInt_le, len_int] at c c'
    have c : ¬ (1024 : Int) ≤ l.data.size := c
    exact called_of hw z (by omega) (fun _ => by omega) h
  · exact .raw (by decide) hw (.refl _)
/-- A Compressed_Block has room for the byte behind the literals, and is still no longer than a Raw_Block. -/
theorem shorter (c : Called w l xs1 err1 out again single) (z : (l.data.size : Int) ≤ 131072)
    (h : ((err1.isNone && decide (l.len ≤ out.len + 5)) = true ∧ ∃ r_7 : Option literalsHeader, (¬r_7 = none ∧ packSized 0 (r_7.getD default) out.len l.len single) ∧ ∃ a, long (r_7.getD default) a ∧
          ((l.len ≤ out.len + a ∧ ∃ r_8, (¬r_8 = none ∧ dropped (xs1.getD default) (r_8.getD default) again vb.highRatio) ∧ xs2 = r_8 ∧ err2 = huff0ErrIncompressible) ∨
            ¬l.len ≤ out.len + a ∧ xs2 = xs1 ∧ err2 = err1)) ∨
      ¬(err1.isNone && decide (l.len ≤ out.len + 5)) = true ∧ xs2 = xs1 ∧ err2 = err1) : Ended 3 w l (err1.isNone && !again) xs2 err2 out again single := by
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
    rcases h with ⟨-, r5, ⟨-, h5⟩, a1, la1, h⟩ | ⟨c, rfl, rfl⟩
    · have la1 : a1.toInt = (((r5.getD default).toNat / 2 ^ 60 : Nat) : Int) := la1
      have k5 : (r5.getD default).toNat / 2 ^ 60 = packLen l.len.toInt.toNat out.len.toInt.toNat := h5.2.1
      rw [lo, oo] at k5
      have k5 : (r5.getD default).toNat / 2 ^ 60 = packLen l.data.size out.data.size := k5
      rw [Int64.le_iff_toInt_le, add_ok (by rw [oo]; omega), lo, oo] at h
      rcases h with ⟨c, r6, ⟨n6, h6⟩, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · rcases xs2 with _ | e6
        · exact absurd rfl n6
        exact ended_dropped p h6
      · exact .packed r p rfl q m (by omega)
    · refine .packed r p rfl q m ?_
      have c : ¬ l.len ≤ out.len + 5 := fun x => c (by show (true && decide _) = true; rw [decide_eq_true x]; rfl)
      rw [Int64.le_iff_toInt_le, lo, o5] at c; omega
theorem size_of_block {x y : List Nat} (h : fencgo.nats res = fencgo.nats o ++ (x ++ y)) (q : x.length = 3) : res.data.size = o.data.size + 3 + y.length := by
  have := size_of_nats h; omega
theorem behind_size (f : behind o a h1) : a.data.size = o.data.size + 3 := by
  have f : fencgo.nats a = _ := f
  have := congrArg List.length f; simpa [le_length] using this
theorem copied_of (x1 : lastSet 0 h1 b) (x2 : sizeSet h1 h2 (conv l.len)) (x3 : typeSet h2 h3 0) (z : (l.data.size : Int) < 2097152) (f : behind o a h3) (sz : res.data.size = a.data.size + l.data.size)
    (g : ∀ k : Nat, res.data[k]! = if k < a.data.size then a.data[k]! else l.data[k - a.data.size]!) : copied b l o res :=
  raw_block f (top_is x1 x2 x3 (by rw [conv_len (by omega)]; omega) (by decide)) (conv_len (by omega)) sz g
theorem repeated_of {v : UInt8} (x1 : lastSet 0 h1 b) (x2 : sizeSet h1 h2 n) (x3 : typeSet h2 h3 1) (z : (n.toNat : Int) < 2097152) (f : behind o a h3) (sz : res.data.size = a.data.size + 1)
    (g : ∀ k : Nat, res.data[k]! = if k = a.data.size then v else a.data[k]!) : repeated b v n o res := rle_block f (top_is x1 x2 x3 (by omega) (by decide)) sz g
/-- huff0 returns no other error for so few literals. -/
theorem Ended.never (e : Ended k w l fresh xs2 err out again single) (i : ¬Err.isSentinel err INC = true) (j : ¬Err.isSentinel err RLE = true) (n : ¬err.isNone = true) : False := by
  cases e with
  | packed => exact n rfl
  | rle x => exact j x
  | raw x => exact i x
theorem packed_len {x h : literalsHeader} {a : Int64} (e : Ended 3 w l fresh xs2 err out again single) (z : (l.data.size : Int) ≤ 131072) (i : err.isNone = true) (q : packSized x h out.len l.len single) (la : long h a) :
    (conv (out.len + a + 1) : UInt32).toNat = out.data.size + packLen l.data.size out.data.size + 1 ∧ h.toNat / 2 ^ 60 = packLen l.data.size out.data.size ∧ out.data.size + packLen l.data.size out.data.size + 1 ≤ l.data.size := by
  cases e with
  | raw i' => rw [not_none i'] at i; cases i
  | rle i' => rw [not_none i'] at i; cases i
  | packed r p c z1 z2 b1 =>
    have lo : l.len.toInt = l.data.size := len_int _
    have oo : out.len.toInt = out.data.size := len_int _
    have la : a.toInt = ((h.toNat / 2 ^ 60 : Nat) : Int) := la
    have k5 : h.toNat / 2 ^ 60 = packLen l.len.toInt.toNat out.len.toInt.toNat := q.2.1
    rw [lo, oo] at k5
    have k5 : h.toNat / 2 ^ 60 = packLen l.data.size out.data.size := k5
    have bd := packLen_bounds (n := l.data.size) (size := out.data.size)
    have t1 : (out.len + a).toInt = out.data.size + packLen l.data.size out.data.size := by rw [add_ok (by rw [oo]; omega), oo]; omega
    have t2 : (out.len + a + 1).toInt = out.data.size + packLen l.data.size out.data.size + 1 := by rw [add_ok (by rw [t1]; show _ ∧ _ ∧ _ ≤ (1 : Int) ∧ (1 : Int) < _; omega), t1]; rfl
    exact ⟨by rw [conv_count (by omega) (by omega), t2]; omega, k5, by omega⟩
/-- Nothing was tried: the table of the dictionary waits for the next block. -/
theorem tiny_block (a : alike s e) (z : (l.data.size : Int) ≤ 131072) (c : copied b l o res) : alone b s t e false l o res ∧ (res.data.size : Int) ≤ o.data.size + l.data.size + 3 := by
  have a : (pk% e) = (pk% s) := a
  have n := size_of_block c (le_length _ _)
  rw [List.length_map, Array.length_toList] at n
  have q : l.data.size = (fencgo.nats l).length := by simp
  refine ⟨⟨_, c, ?_⟩, by omega⟩
  rw [q]
  exact alone_wait (congrArg (fun x : Pk => x.held.standing (t.map fun s => (pk% s).held)) a) (by rw [← q]; omega)
/-- It still waits, or it is used. -/
theorem waits_tiny (a : alike s e) (w : waits s t false) : waits e t false := by
  have a : (pk% e) = (pk% s) := a
  unfold waits; rw [a]; exact w
theorem waits_took (g : Took s t xs used) : waits e t used := by
  unfold waits; rw [g.t]; exact fun n => absurd rfl n
theorem raw_alone (g : Took s t xs used) (e : Ended k (xs.getD default) l fresh xs2 err out again single) (z : (l.data.size : Int) ≤ 131072) (i : Err.isSentinel err INC = true) (c : copied b l o res) :
    alone b s t (xs2.getD default) used l o res ∧ (res.data.size : Int) ≤ o.data.size + l.data.size + 3 := by
  obtain ⟨w, rfl, -, st⟩ := g.s
  have n := size_of_block c (le_length _ _)
  rw [List.length_map, Array.length_toList] at n
  have q : l.data.size = (fencgo.nats l).length := by simp
  refine ⟨⟨_, c, ?_⟩, by omega⟩
  rw [g.t]
  cases e with
  | raw _ _ y => rw [q]; exact .of st (y.alone_raw (by rw [← q]; omega))
  | rle _ j => exact absurd i j
  | packed => cases i
theorem rle_alone (g : Took s t xs used) (e : Ended k (xs.getD default) l fresh xs2 err out again single) (z : (l.data.size : Int) ≤ 131072) (i : ¬Err.isSentinel err INC = true) (j : Err.isSentinel err RLE = true)
    (c : repeated b (l.data[(Int64.toInt 0).toNat]!) (conv l.len) o res) : alone b s t (xs2.getD default) used l o res ∧ (res.data.size : Int) ≤ o.data.size + l.data.size + 3 := by
  obtain ⟨w, rfl, -, st⟩ := g.s
  have n := size_of_block c (le_length _ _)
  have n : res.data.size = o.data.size + 3 + 1 := n
  have q : l.data.size = (fencgo.nats l).length := by simp
  cases e with
  | raw i' => exact absurd i' i
  | packed => cases j
  | rle _ _ _ m p =>
    refine ⟨⟨_, c, ?_⟩, by omega⟩
    rw [g.t, conv_len (by omega)]
    have m : Packs _ _ _ (hd w) (hd _) .rle := m
    rw [q]
    exact .of st (Stays.alone_rle (.left m.2.1 m.2.2.2) (by rw [← q]; exact p) (by rw [← q]; omega) m.2.2.1 (head_of p))
theorem packed_alone {v : huff0Scratch} {x : literalsHeader} {r14 : Option literalsHeader} {a : Int64} (g : Took s t xs used) (e : Ended 3 (xs.getD default) l fresh xs2 err out again single) (z : (l.data.size : Int) ≤ 131072)
    (i : err.isNone = true) (hv : xs2 = some v)
    (kd : (again = true ∧ ∃ r_12 : Option literalsHeader, (¬r_12 = none ∧ kind 0 (r_12.getD default) 3) ∧ x = r_12.getD default) ∨ ¬again = true ∧ ∃ r_12 : Option literalsHeader, (¬r_12 = none ∧ kind 0 (r_12.getD default) 2) ∧ x = r_12.getD default)
    (q : packSized x (r14.getD default) out.len l.len single) (la : long (r14.getD default) a) (y1 : lastSet 0 h4 b) (y2 : sizeSet h4 h1 (conv l.len)) (y3 : typeSet h1 h2 2)
    (sz : sizeSet h2 h3 (conv (out.len + a + 1))) (f1 : behind o a1 h3) (f2 : follows a1 a2 (r14.getD default))
    (p1 : a3.data.size = a2.data.size + out.data.size ∧ ∀ k : Nat, a3.data[k]! = if k < a2.data.size then a2.data[k]! else out.data[k - a2.data.size]!)
    (p2 : res.data.size = a3.data.size + 1 ∧ ∀ k : Nat, res.data[k]! = if k = a3.data.size then 0 else a3.data[k]!) :
    alone b s t { v with Reuse := 0 } used l o res ∧ (res.data.size : Int) ≤ o.data.size + l.data.size + 3 := by
  obtain ⟨w, rfl, -, st⟩ := g.s
  cases e with
  | raw i' => rw [not_none i'] at i; cases i
  | rle i' => rw [not_none i'] at i; cases i
  | packed r p c z1 z2 b1 =>
    cases hv
    obtain ⟨t3, k5, lq⟩ := packed_len (.packed r p c z1 z2 b1) z rfl q la
    have bd := packLen_bounds (n := l.data.size) (size := out.data.size)
    have e3 := top_sized (top_is y1 y2 y3 (by rw [conv_len (by omega)]; omega) (by decide)) (by rw [conv_len (by omega)]; omega) (by decide) sz
    rw [t3] at e3
    have f1 : fencgo.nats a1 = _ := f1
    have f2 := sect_of f2 p1.1 p1.2
    have bk := fencgo.push_nats p2.1 p2.2
    have sl : (le ((r14.getD default).toNat / 2 ^ 60) (r14.getD default).toNat ++ fencgo.nats out).length = packLen l.data.size out.data.size + out.data.size := by
      rw [List.length_append, le_length, k5]; simp
    generalize hs : le ((r14.getD default).toNat / 2 ^ 60) (r14.getD default).toNat ++ fencgo.nats out = sect at *
    rw [f2, f1, e3] at bk
    have bk : fencgo.nats res = fencgo.nats o ++ (top b 2 (sect.length + 1) ++ (sect ++ [0])) := by
      rw [bk, sl]; simp only [List.append_assoc]
      congr 2
      show le 3 _ = le 3 _
      congr 1
      show _ + 2 * 2 + _ = _; omega
    have n := size_of_block bk (le_length _ _)
    rw [List.length_append, sl] at n
    have n : res.data.size = o.data.size + 3 + (packLen l.data.size out.data.size + out.data.size + 1) := n
    refine ⟨⟨_, bk, ?_⟩, by omega⟩
    have ln : (fencgo.nats l).length = l.len.toInt.toNat := by rw [len_int]; simp
    have lt : (fencgo.nats out).length = out.len.toInt.toNat := by rw [len_int]; simp
    have q1 := q.1
    rw [← ln, ← lt] at q1
    have p : Packs _ _ _ (hd w) (hd _) (.packed _ _ _ again) := p
    rw [g.t]
    refine .of st (Continues.alone ?_ (by rw [sl]; omega))
    rw [← hs]
    rcases kd with ⟨rfl, r11, ⟨-, kd⟩, rfl⟩ | ⟨c', r11, ⟨-, kd⟩, rfl⟩
    · rw [kind_mod kd (by decide)] at q1
      exact p.2.2.again q1 rfl rfl
    · cases again
      · rw [kind_mod kd (by decide)] at q1
        exact p.2.2.fresh q1 rfl rfl
      · exact absurd rfl c'
end
theorem blockEnc.encodeRawTo.correct : blockEnc.encodeRawTo.spec := by
  intro b o l
  rcases b with _ | b
  · exact of_false (by simp)
  vcgen [blockEnc.encodeRawTo]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals (try (z_fact x := behind_size))
  all_goals first
    | with_reducible assumption
    | exact rfl
    | omega
    | exact Option.some_ne_none _
    | (rw [conv_len (by omega)]; omega)
    | decide
    | z_use copied_of
theorem blockEnc.encodeRLE.correct : blockEnc.encodeRLE.spec := by
  intro b o v n
  rcases b with _ | b
  · exact of_false (by simp)
  vcgen [blockEnc.encodeRLE]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals (try (z_fact x := behind_size))
  all_goals first
    | with_reducible assumption
    | exact rfl
    | omega
    | exact Option.some_ne_none _
    | decide
    | z_use repeated_of
theorem blockEnc.encodeLits.correct : blockEnc.encodeLits.spec := by
  intro b o l raw s t
  rcases b with _ | b
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  vcgen +jp [blockEnc.encodeLits]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals (try (z_fact g := took))
    all_goals (try (z_fact c := packed_or g))
    all_goals (try (z_fact e := shorter c))
    all_goals (try (z_fact m0 := e.never))
    all_goals (try (exact m0.elim))
    all_goals (try (obtain ⟨c1, c2, c3⟩ := c.facts))
    all_goals (try (obtain ⟨e1, e2, e3⟩ := e.facts))
    all_goals have ln := len_int l
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals (try (have lz : (l.data.size : Int) < 2097152 := by omega))
    all_goals (try (z_fact m0 := there))
    all_goals (try (z_fact m1 := close_none))
    all_goals (try (have c4 := c3 m1))
    all_goals (try (have e4 := e3.resolve_left a!))
    all_goals (try (have e5 := e4.2.resolve_left a!))
    all_goals (try (z_fact m1 := packed_len e))
    all_goals (try (z_fact m2 := behind_size))
    all_goals (try (z_fact m4 := pack_counted))
    all_goals (try (z_fact m3 := follows_size))
    all_goals (try have m8 := g.facts)
    all_goals (try (z_fact m5 := copied_of))
    all_goals (try (z_fact m6 := raw_alone g e))
    all_goals (first
      | with_reducible assumption
      | exact rfl
      | omega
      | exact Option.some_ne_none _
      | decide
      | (rw [conv_len (by omega)]; omega)
      | exact (ready_alike a! a!).1
      | exact ready_alike a! a!
      | exact c2.1
      | exact e2
      | (rw [len_int]; omega)
      | exact short_of c4.2.1 c4.2.2
      | exact short_of e5.2.1 e5.2.2
      | exact m6.1
      | exact (tiny_block a! a! a!).1
      | exact waits_tiny a! a!
      | exact waits_took g
      | exact m8.1
      | exact m8.2
      | (simp only [Int64.le_iff_toInt_le, len_int] at *; have : Int64.toInt 1024 = 1024 := rfl; omega)
      | exact (rle_alone g e a! a! a! (repeated_of a! a! a! (by rw [conv_len (by omega)]; omega) a! a! a!)).1
      | exact (packed_alone g e a! a! rfl a! a! a! a! a! a! a! a! a! ⟨a!, a!⟩ ⟨a!, a!⟩).1
      | exact (packed_alone g e a! a! rfl a! a! a! a! a! a! a! a! a! ⟨a!, a!⟩ ⟨a!, a!⟩).2
      | exact ready_reuse (m := 0) e2
      | exact ((a! : _ → huffReady _) m0).1
      | skip)
end encgo
