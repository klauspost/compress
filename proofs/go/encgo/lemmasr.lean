import encgo.lemmast
import encgo.blocks
import Bridge.EncodedFacts
import Bridge.SectionFacts
/-! What `encodeBlock` has: how much the sequences make, which table each part has for the next block, and the bytes of the block. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Written
variable {org lits : Slice UInt8} {sq sq' : Slice seq} {b : Bool}
abbrev asNum (s : seq) : Num := ⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩
abbrev nums (sq : Slice seq) : List Num := sq.data.toList.map asNum
/-! ### The sequences -/
theorem nats_small {s : Slice UInt8} : ∀ x ∈ nb s, x < 256 := fun x m => by
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 m; exact v.toNat_lt
theorem mem_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih => rcases List.mem_cons.1 h with rfl | h
                   · simp
                   · have := ih h; simp only [List.sum_cons]; omega
theorem many_sum {l : List Nat} (h : ∀ x ∈ l, 3 ≤ x) : 3 * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a (by simp); have := ih fun x m => h x (by simp [m]); simp only [List.sum_cons, List.length_cons]; omega
theorem made_small (M : made org lits sq) (z : (org.data.size : Int) ≤ 131072) : small sq ∧ (sq.data.size : Int) ≤ 65535 ∧ (lits.data.size : Int) + 3 * sq.data.size ≤ org.data.size := by
  obtain ⟨⟨w, h, p, r, m⟩, o⟩ := M
  obtain ⟨a, b⟩ := m.sizes
  simp only [List.length_map, Array.length_toList] at a b
  have t := many_sum (l := ((sq.data.toList.map asNum).map (·.ml))) fun x m => by
    simp only [List.map_map, List.mem_map, Function.comp] at m; obtain ⟨s, -, rfl⟩ := m; show 3 ≤ _ + 3; omega
  simp only [List.length_map, Array.length_toList] at t
  have a : org.data.size = lits.data.size + ((sq.data.toList.map asNum).map (·.ml)).sum := a
  have b : ((sq.data.toList.map asNum).map (·.ll)).sum ≤ lits.data.size := b
  refine ⟨fun k hk => ?_, by omega, by omega⟩
  have g : sq.data[k]! ∈ sq.data.toList := by rw [getElem!_pos _ k hk]; exact Array.getElem_mem_toList hk
  have x := mem_sum (List.mem_map_of_mem (f := (·.ll)) (List.mem_map_of_mem (f := asNum) g))
  have y := mem_sum (List.mem_map_of_mem (f := (·.ml)) (List.mem_map_of_mem (f := asNum) g))
  have x : (sq.data[k]!).litLen.toNat ≤ _ := x
  have y : (sq.data[k]!).matchLen.toNat + 3 ≤ _ := y
  exact ⟨by omega, by omega, o k hk⟩
theorem made_none (M : made org lits sq) (z : sq.data.size = 0) : lits = org ∧ nums sq = [] := by
  have e : nums sq = [] := by rw [List.map_eq_nil_iff, Array.toList_eq_nil_iff]; exact Array.eq_empty_of_size_eq_zero z
  obtain ⟨⟨w, h, p, r, m⟩, -⟩ := M
  have m : Makes w h p (nums sq) (nb lits) (nb org) r := m
  rw [e] at m
  have q := m.none nats_small nats_small
  have q := (List.map_inj_right fun a b h => UInt8.toNat_inj.1 h).1 q
  exact ⟨by cases lits; cases org; cases (Array.toList_inj.1 q); rfl, e⟩
theorem made_same (M : made org lits sq) (z : sq.data.size = 1) (p : 0 < org.data.size) (l1 : lits.data.size ≤ 1) (hl : (sq.data[0]!).litLen.toNat = lits.data.size) (h4 : (sq.data[0]!).offset.toNat = 4) :
    nb org = List.replicate ((sq.data[0]!).matchLen.toNat + 3 + (sq.data[0]!).litLen.toNat) (org.data[0]!).toNat ∧ org.data.size = (sq.data[0]!).matchLen.toNat + 3 + (sq.data[0]!).litLen.toNat := by
  obtain ⟨⟨w, h, r0, r, m⟩, -⟩ := M
  have e : nums sq = [⟨(sq.data[0]!).litLen.toNat, (sq.data[0]!).matchLen.toNat + 3, 4⟩] := by
    refine List.ext_getElem (by simp [z]) fun i h1 h2 => ?_
    have : i = 0 := by simp at h2; exact h2
    subst this
    have g : (0 : Nat) < sq.data.size := by omega
    rw [getElem!_pos _ 0 g] at h4 ⊢
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_cons_zero, asNum, h4]
  have m : Makes w h r0 (nums sq) (nb lits) (nb org) r := m
  rw [e] at m
  have q := m.same (by rw [nb_len]; exact hl) (by rw [nb_len]; exact l1) nats_small (by rw [nb_len]; exact p)
  have hd : (nb org).headD 0 = (org.data[0]!).toNat := by
    rw [List.headD_eq_head?_getD, head_of p]; rfl
  rw [hd] at q
  exact ⟨q, by have := congrArg List.length q; rwa [nb_len, List.length_replicate] at this⟩
/-- Only their codes change. -/
theorem numbered_rfl : numbered sq sq := ⟨rfl, fun _ _ => rfl⟩
theorem numbered_of (A : allCoded sq sq') : numbered sq sq' := ⟨A.1, A.2.1⟩
theorem nums_same (A : numbered sq sq') : nums sq' = nums sq := by
  refine List.ext_getElem (by simp [A.1]) fun i h1 h2 => ?_
  simp only [List.length_map, Array.length_toList] at h1 h2
  have q := A.2 i h2
  rw [getElem!_pos _ i h1, getElem!_pos _ i h2] at q
  have a := congrArg seq.litLen q; have b := congrArg seq.matchLen q; have c := congrArg seq.offset q
  dsimp only at a b c
  simp only [List.getElem_map, Array.getElem_toList, asNum, a, b, c]
/-! ### The tables for the next block -/
section
variable {t : Int64} {r v c0 c1 p : fseEncoder} {m : UInt8}
theorem kpo_kp {d : fseEncoder} {k : Kept} (h : kpo d = some k) : k = kp d := by
  unfold kpo at h; split at h
  · cases h
  · rename_i c
    have c : d.useRLE = false := by cases e : d.useRLE <;> simp_all
    rw [kp_fse c]; exact (Option.some.inj h).symm
theorem blank_ext (B : blank r) (X : extended t r v) : blank v := by
  obtain ⟨-, -, x3, -⟩ := X
  obtain ⟨b1, b2, b3, b4, b5⟩ := B
  exact ⟨by rw [x3]; exact b1, by rw [x3]; exact b2, by rw [x3]; exact b3, by rw [x3]; exact b4, by rw [x3]; exact b5⟩
theorem good_ext (S : suits t r sq) (X : extended t r v) (u : r.useRLE = false) : good t v := by
  have S' := suits_ext S X
  have x := X.2.2.1
  have u' : v.useRLE = false := by rw [x]; exact u
  have s1 := suits_suits S'
  rw [kp_fse u'] at s1
  obtain ⟨-, s2, s3, s4, -, s6, s7, -⟩ := S'
  cases s1 with | fse h1 h2 h3 h4 h5 => exact ⟨u', s3, s4, h2, s6, s7, h1, h3, X.1⟩
theorem blank_swap (P : previous t p) : blank { p with reUsed := false } := ⟨P.2.2.1, P.1.1, rfl, P.2.1, P.2.2.2⟩
/-- The table that a block has used, of the new ones: it is the one of the block before for the next block. -/
theorem previous_new (B : blank r) (S : suits t r sq) (X : extended t r v) : previous t { v with reUsed := true } := by
  have B' := blank_ext B X
  refine ⟨⟨B'.2.1, ?_⟩, B'.2.2.2.1, B'.1, B'.2.2.2.2⟩
  cases u : r.useRLE with
  | true => exact .inl (by rw [X.2.2.1]; exact u)
  | false => have g := good_ext S X u; exact .inr (.inr ⟨rfl, g⟩)
theorem mode_is (n : UInt8) : (m.toNat : Int) = n.toNat ↔ m = n := Int.ofNat_inj.trans UInt8.toNat_inj
theorem mode_1 : (m.toNat : Int) = 1 ↔ m = 1 := mode_is 1
theorem mode_2 : (m.toNat : Int) = 2 ↔ m = 2 := mode_is 2
theorem mode_3 : (m.toNat : Int) = 3 ↔ m = 3 := mode_is 3
theorem mode_new : ((m.toNat : Int) = 1 ∨ (m.toNat : Int) = 2) ↔ (m = 1 ∨ m = 2) := or_congr mode_1 mode_2
/-- What `own` and `compareSwap` leave of one part. `r` is the table that `chooseComp` gave, and `v` has its extra bits. -/
theorem turned {r' : fseEncoder} (S : suits t r sq) (E : equal r r') (X : extended t r' v) (e1 : (m.toNat : Int) = 1 ∨ (m.toNat : Int) = 2 → equal r c0) (e3 : (m.toNat : Int) = 3 → equal r p)
    (o1 : (m.toNat : Int) = 1 ∨ (m.toNat : Int) = 2 → equal c1 v) (o2 : ¬ (m.toNat : Int) = 1 ∧ ¬ (m.toNat : Int) = 2 → equal c1 c0) (B : blank c0) (P : previous t p) : blank c1 ∧ ∀ c2 p2, swapped m c1 p c2 p2 → blank c2 ∧ previous t p2 ∧ ∀ k, kpo p2 = some k → k = kp r := by
  obtain rfl : r = r' := E
  rw [mode_new] at e1 o1; rw [mode_1, mode_2] at o2; rw [mode_3] at e3
  by_cases h : m = 1 ∨ m = 2
  · obtain rfl : r = c0 := e1 h
    obtain rfl : c1 = v := o1 h
    refine ⟨blank_ext B X, fun c2 p2 w => ?_⟩
    unfold swapped at w; rw [ite_eq_left h] at w; obtain ⟨rfl, rfl⟩ := w
    refine ⟨blank_swap P, previous_new B S X, fun k hk => (kpo_kp hk).trans ?_⟩
    rw [X.2.2.1]; rfl
  · obtain rfl : c1 = c0 := o2 ⟨fun g => h (.inl g), fun g => h (.inr g)⟩
    refine ⟨B, fun c2 p2 w => ?_⟩
    unfold swapped at w; rw [ite_eq_right h] at w; obtain ⟨rfl, w⟩ := w
    refine ⟨B, ?_⟩
    split at w
    · next g => obtain rfl : r = p := e3 g
                subst w; exact ⟨P, fun k hk => kpo_kp hk⟩
    · subst w
      exact ⟨⟨⟨P.1.1, .inr (.inl rfl)⟩, P.2.1, P.2.2.1, P.2.2.2⟩, fun k hk => by simp [kpo] at hk⟩
end
/-! ### The bytes -/
section
variable {o a c r r0 r1 r2 r3 res t : Slice UInt8} {s w e : huff0Scratch} {d x xs : Option huff0Scratch} {b b' used fresh : Bool} {lp fp mp lp' fp' mp' l f m l' f' m' : fseEncoder} {h1 h2 h3 h4 : blockHeader}
abbrev dt (d : Option huff0Scratch) : Option Held := d.map hd
abbrev kpo3 (l f m : fseEncoder) : Zstd.Seq.Part → Option Kept | .ll => kpo l | .off => kpo f | .ml => kpo m
/-- `blocked`, with the names from here. -/
theorem blocked_of {popped : Bool} {blk : List Nat} (h : nb res = nb o ++ blk) (g : Encoded b ⟨hd s, dt d, kpo3 lp fp mp⟩ ⟨hd e, if used then none else dt d, kpo3 lp' fp' mp'⟩ popped blk (nums sq) (nb lits) (nb org)) :
    blocked b s d e used popped lp fp mp lp' fp' mp' org lits sq o res := ⟨blk, h, g⟩
theorem waits_nil {b : Bool} : waits e none b := by unfold waits; cases b <;> exact fun n => absurd rfl n
theorem waits_used : waits e d d.isSome := by unfold waits; cases d <;> exact fun n => absurd rfl n
theorem gone_dict : (if d.isSome then none else dt d) = none := by cases d <;> rfl
/-- No sequences. -/
theorem blocked_none (M : made org lits sq) (z : sq.data.size = 0) (A : alone b s d e used lits o res) : blocked b s d e used false lp fp mp lp fp mp org lits sq o res := by
  obtain ⟨blk, h, a⟩ := A
  refine blocked_of h (.inl ⟨rfl, ?_⟩)
  rw [(made_none M z).2]; exact a.carries
/-- The bytes of the block in the place of its sequences. -/
theorem blocked_bytes (A : alone b s d e used org o res) : blocked b s d e used true lp fp mp lp fp mp org lits sq o res := by
  obtain ⟨blk, h, a⟩ := A
  exact blocked_of h (.inr ⟨.inl rfl, a.carries⟩)
theorem sum32 {a b : UInt32} (h : a.toNat + 3 + b.toNat < 2 ^ 32) : (a + 3 + b).toNat = a.toNat + 3 + b.toNat := by
  rw [UInt32.toNat_add, UInt32.toNat_add]; show ((_ + 3) % 2 ^ 32 + _) % 2 ^ 32 = _; omega
/-- An RLE_Block in the place of its one sequence. -/
theorem blocked_same (M : made org lits sq) (z : (org.data.size : Int) ≤ 131072) (q : sq.len = 1) (p : 0 < org.len) (l1 : lits.len ≤ 1) (hl : (sq.data[(Int64.toInt 0).toNat]!).litLen = conv lits.len)
    (h4 : (sq.data[(Int64.toInt 0).toNat]!).offset - 3 = 1) :
    (((sq.data[(Int64.toInt 0).toNat]!).matchLen + 3 + (sq.data[(Int64.toInt 0).toNat]!).litLen).toNat : Int) < 2097152 ∧
    ∀ b o res, repeated b (org.data[(Int64.toInt 0).toNat]!) ((sq.data[(Int64.toInt 0).toNat]!).matchLen + 3 + (sq.data[(Int64.toInt 0).toNat]!).litLen) o res →
      (res.data.size : Int) ≤ o.data.size + org.data.size + 3 ∧ ∀ s d lp fp mp, blocked b s d s false false lp fp mp lp fp mp org lits sq o res := by
  have q : sq.data.size = 1 := by have := congrArg Int64.toInt q; rw [len_int] at this; exact Int.ofNat_inj.1 this
  have p : 0 < org.data.size := by rw [Int64.lt_iff_toInt_lt, len_int] at p; exact Int.ofNat_lt.1 p
  have l1 : lits.data.size ≤ 1 := by rw [Int64.le_iff_toInt_le, len_int] at l1; exact Int.ofNat_le.1 l1
  have i0 : (Int64.toInt 0).toNat = 0 := rfl
  rw [i0] at hl h4 ⊢
  have hl : (sq.data[0]!).litLen.toNat = lits.data.size := by rw [hl, conv_len (by omega)]
  have h4 : (sq.data[0]!).offset.toNat = 4 := by
    have := congrArg (· + 3) h4; simp only [UInt32.sub_add_cancel] at this; rw [this]; rfl
  obtain ⟨e, n⟩ := made_same M q p l1 hl h4
  have k := sum32 (a := (sq.data[0]!).matchLen) (b := (sq.data[0]!).litLen) (by omega)
  rw [k]
  refine ⟨by omega, fun b o res R => ?_⟩
  have R : nb res = nb o ++ (top b 1 _ ++ [_]) := R
  rw [k, ← n] at R
  have g := congrArg List.length R
  rw [List.length_append, nb_len, nb_len, List.length_append] at g
  have g : res.data.size = o.data.size + (3 + 1) := g
  refine ⟨by omega, fun s d lp fp mp => blocked_of R (.inr ⟨.inr ⟨_, _, rfl⟩, ?_⟩)⟩
  rw [e, ← n]
  exact carries_rle p (by omega)
/-- What the output is when the bitstream is there. -/
theorem grown (f0 : behind o r0 h1) (L : littered s d w lits r0 r1) (F : fronted r1 r2 sq' lp fp mp l f m) (A : allCoded sq sq') (S : said r2 r3 sq' l' f' m') (e1 : equal l l') (e2 : equal f f') (e3 : equal m m') :
    ∃ sect front stream, nb r3 = nb o ++ (le 3 h1.toNat ++ (sect ++ (front ++ stream))) ∧ Continues (hd s) (dt d) (hd w) none sect (nb lits) ∧ Front (kpo3 lp fp mp) (nums sq).length (k3 l f m) front ∧
      Says (k3 l f m) (nums sq) stream := by
  obtain rfl : l = l' := e1; obtain rfl : f = f' := e2; obtain rfl : m = m' := e3
  have f0 : nb r0 = nb o ++ le 3 h1.toNat := f0
  obtain ⟨sect, h, c⟩ := L
  obtain ⟨front, h', F⟩ := F
  obtain ⟨stream, h'', S⟩ := S
  have h : nb r1 = nb r0 ++ sect := h
  have h' : nb r2 = nb r1 ++ front := h'
  have h'' : nb r3 = nb r2 ++ stream := h''
  have n := nums_same (numbered_of A)
  refine ⟨sect, front, stream, ?_, c, ?_, n ▸ S⟩
  · rw [h'', h', h, f0]; simp only [List.append_assoc]
  · rw [List.length_map, Array.length_toList, ← A.1]; exact F
theorem grown_size {x : List Nat} {n : Nat} (h : nb r3 = nb o ++ (le 3 n ++ x)) : (r3.data.size : Int) = o.data.size + 3 + x.length := by
  have := congrArg List.length h
  rw [List.length_append, nb_len, nb_len, List.length_append, le_length] at this; omega
/-- The output without the block. -/
theorem cut_back {x : List Nat} (h : nb r3 = nb o ++ x) (z : (a.data.size : Int) = Int64.toInt o.len - Int64.toInt 0) (g : ∀ k : Nat, k < a.data.size → a.data[k]! = r3.data[(Int64.toInt 0).toNat + k]!) : a = o := by
  have i0 : Int64.toInt 0 = 0 := rfl
  rw [len_int, i0] at z
  refine slice_eq (by omega) fun k hk => ?_
  rw [g k hk]
  have e : (Int64.toInt 0).toNat + k = k := Nat.zero_add k
  rw [e]
  have n := congrArg List.length h
  rw [List.length_append, nb_len, nb_len] at n
  have u := congrArg (fun l : List Nat => l.getD k 0) h
  have hk' : k < o.data.size := by omega
  have hk3 : k < r3.data.size := by omega
  simp only [List.getD_eq_getElem?_getD] at u
  rw [List.getElem?_append_left (by rw [nb_len]; exact hk')] at u
  simpa [hk', hk3, UInt8.toNat_inj] using u
/-- A decoder that the encoder was right about before the block: it is right about it without the literals section too. -/
theorem undone_right (U : undone s d w fresh) (h : (fresh = true ∧ (hd e) = (hd w).restored) ∨ ¬ fresh = true ∧ e = w) : ∀ t, ((hd s).standing (dt d)).Agrees t → ((hd e).standing none).Agrees t := fun t g => by
  have U := U t g
  rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩
  · rw [h]; exact U
  · rwa [ite_eq_right h] at U
theorem restored_or (h : (fresh = true ∧ ∃ _ : Bool, ((¬ x = none ∧ able (x.getD default)) ∧ restored w (x.getD default)) ∧ logs w (x.getD default)) ∨ ¬ fresh = true ∧ x = xs) (hx : ¬ xs = none) (hw : xs.getD default = w) (hr : huffReady w) :
    (¬ x = none ∧ huffReady (x.getD default)) ∧ ((fresh = true ∧ hd (x.getD default) = (hd w).restored) ∨ ¬ fresh = true ∧ x.getD default = w) := by
  rcases h with ⟨g, -, ⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨g, rfl⟩
  · exact ⟨⟨h1, ready_logs hr h2 h4⟩, .inl ⟨g, h3⟩⟩
  · exact ⟨⟨hx, by rw [hw]; exact hr⟩, .inr ⟨g, hw⟩⟩
/-- The literals and nothing else, after all. -/
theorem blocked_lits (E : a = o) (R : ∀ t, ((hd s).standing (dt d)).Agrees t → ((hd w).standing none).Agrees t) (A : alone b w none e used org a res) : blocked b s d e d.isSome true lp fp mp lp fp mp org lits sq o res := by
  subst E
  obtain ⟨blk, h, a⟩ := A
  refine blocked_of h (.inr ⟨.inl rfl, ?_⟩)
  rw [gone_dict]
  have a : Alone b (hd w) none (hd e) (if used then none else none) blk (nb org) := a
  have z : (if used then none else none : Option Held) = none := by cases used <;> rfl
  rw [z] at a
  exact Carries.after (b := ⟨hd w, none, kpo3 lp fp mp⟩) (fun h g => ⟨R _ g.1, g.2⟩) a.carries
theorem copied_size (C : copied b org o res) : (res.data.size : Int) = o.data.size + org.data.size + 3 := by
  have n := size_of_block C (le_length _ _)
  rw [List.length_map, Array.length_toList] at n; omega
/-- A Raw_Block, after all. -/
theorem blocked_raw (E : a = o) (R : ∀ t, ((hd s).standing (dt d)).Agrees t → ((hd e).standing none).Agrees t) (z : (org.data.size : Int) ≤ 131072) (C : copied b org a res) : blocked b s d e d.isSome true lp fp mp lp fp mp org lits sq o res := by
  subst E
  refine blocked_of C (.inr ⟨.inl rfl, ?_⟩)
  rw [gone_dict, ← nb_len]
  exact carries_raw R (by rw [nb_len]; omega)
theorem unused_right : ∀ t, ((hd s).standing (dt d)).Agrees t → ((hd { e with Reuse := 2 }).standing none).Agrees t := fun _ _ => .inl (by rw [standing_none rfl])
theorem nats_set {n : Nat} {v : UInt8} (z : c.data.size = a.data.size) (h : ∀ k : Nat, c.data[k]! = if k = n then v else a.data[k]!) : nb c = (nb a).set n v.toNat := by
  refine List.ext_getElem (by simp [z]) fun i h1 h2 => ?_
  have h1' : i < c.data.size := by simpa using h1
  have h2' : i < a.data.size := by omega
  have q := h i
  rw [getElem!_pos _ i h1'] at q
  rw [List.getElem_set]
  simp only [List.getElem_map, Array.getElem_toList, q]
  by_cases e : n = i
  · simp [e]
  · simp [e, Ne.symm e, h2']
/-- The header with the size, over the one without. -/
theorem set_top {x p y : List Nat} {c1 c2 : Slice UInt8} {n : Nat} (h : nb r = x ++ (p ++ y)) (hp : p.length = 3) (n0 : n = x.length) (ht : (nb t).length = 3) (z0 : c.data.size = r.data.size) (g0 : ∀ k : Nat, c.data[k]! = if k = n then t.data[0]! else r.data[k]!)
    (z1 : c1.data.size = c.data.size) (g1 : ∀ k : Nat, c1.data[k]! = if k = n + 1 then t.data[1]! else c.data[k]!) (z2 : c2.data.size = c1.data.size) (g2 : ∀ k : Nat, c2.data[k]! = if k = n + 2 then t.data[2]! else c1.data[k]!) :
    nb c2 = x ++ (nb t ++ y) := by
  subst n0
  have q : nb t = [(t.data[0]!).toNat, (t.data[1]!).toNat, (t.data[2]!).toNat] := by
    have s : t.data.size = 3 := by rwa [nb_len] at ht
    refine List.ext_getElem (by simp [s]) fun i h1 h2 => ?_
    have h1' : i < t.data.size := by simpa using h1
    have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases i3 with rfl | rfl | rfl <;> simp [h1']
  obtain ⟨p0, p1, p2, rfl⟩ : ∃ a b c, p = [a, b, c] := by
    match p, hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rw [nats_set z2 g2, nats_set z1 g1, nats_set z0 g0, h, q]
  simp
theorem top_there (z : (a.data.size : Int) = Int64.toInt 0) (f : behind a t h1) : Int64.toInt 0 < (t.data.size : Int) ∧ Int64.toInt 1 < (t.data.size : Int) ∧ Int64.toInt 2 < (t.data.size : Int) := by
  have := behind_size f
  have z : (a.data.size : Int) = 0 := z
  show 0 < _ ∧ 1 < _ ∧ 2 < _
  omega
theorem top_after (y1 : lastSet 0 h1 b) (y2 : typeSet h1 h2 2) : h2.toNat = b.toNat + 2 * 2 + 8 * 0 := by
  have x1 := y1 0 0 0 (by decide) (by decide) (by decide) rfl
  exact y2 b.toNat 0 0 bit_lt (by decide) (by decide) x1
/-- The sequences and the literals. -/
theorem blocked_all {sect front stream : List Nat} {c1 c2 t0 : Slice UInt8} {nn : UInt32} (h : nb r = nb o ++ (le 3 h2.toNat ++ (sect ++ (front ++ stream)))) (C : Continues (hd s) (dt d) (hd e) none sect (nb lits))
    (F : Front (kpo3 lp fp mp) (nums sq).length (k3 l f m) front) (S : Says (k3 l f m) (nums sq) stream) (ne : sq.data.size ≠ 0) (lb : b' = true ↔ b = true)
    (k0 : ∀ k, kpo lp' = some k → k = kp l) (k1 : ∀ k, kpo fp' = some k → k = kp f) (k2 : ∀ k, kpo mp' = some k → k = kp m)
    (y1 : lastSet 0 h1 b) (y2 : typeSet h1 h2 2) (y3 : sizeSet h2 h3 nn) (hn : nn.toNat = (sect ++ (front ++ stream)).length) (small : (sect ++ (front ++ stream)).length ≤ 2 ^ 17)
    (z : (t0.data.size : Int) = Int64.toInt 0) (ht : behind t0 t h3)
    (z0 : c.data.size = r.data.size) (g0 : ∀ k : Nat, c.data[k]! = if k = (Int64.toInt o.len).toNat then t.data[(Int64.toInt 0).toNat]! else r.data[k]!)
    (z1 : c1.data.size = c.data.size) (g1 : ∀ k : Nat, c1.data[k]! = if k = (Int64.toInt (o.len + 1)).toNat then t.data[(Int64.toInt 1).toNat]! else c.data[k]!)
    (z2 : c2.data.size = c1.data.size) (g2 : ∀ k : Nat, c2.data[k]! = if k = (Int64.toInt (o.len + 2)).toNat then t.data[(Int64.toInt 2).toNat]! else c1.data[k]!) (ho : (o.data.size : Int) < 34359738368) :
    blocked b' s d e d.isSome false lp fp mp lp' fp' mp' org lits sq o c2 := by
  obtain rfl : b' = b := Bool.eq_iff_iff.2 lb
  have x3 := y3 b'.toNat 2 0 bit_lt (by decide) (by decide) (top_after y1 y2)
  have ht : nb t = nb t0 ++ le 3 _ := ht
  have t00 : nb t0 = [] := List.eq_nil_of_length_eq_zero (by rw [nb_len]; exact Int.ofNat_inj.1 z)
  rw [t00, List.nil_append, x3, hn] at ht
  have ol := len_int o
  have o1 : (Int64.toInt (o.len + 1)).toNat = o.data.size + 1 := by rw [add_ok (by rw [ol]; exact ⟨by omega, by omega, by decide, by decide⟩), ol]; exact Int.toNat_natCast (o.data.size + 1)
  have o2 : (Int64.toInt (o.len + 2)).toNat = o.data.size + 2 := by rw [add_ok (by rw [ol]; exact ⟨by omega, by omega, by decide, by decide⟩), ol]; exact Int.toNat_natCast (o.data.size + 2)
  rw [ol, Int.toNat_natCast] at g0; rw [o1] at g1; rw [o2] at g2
  have q := set_top h (le_length _ _) (by rw [nb_len]) (by rw [ht]; exact le_length _ _) z0 g0 z1 g1 z2 g2
  rw [ht] at q
  refine blocked_of q (.inl ⟨rfl, ?_⟩)
  rw [gone_dict]
  refine C.carries (fun n => ne (by simpa using congrArg List.length n)) F S small fun p x hx => ?_
  cases p
  · exact k0 _ hx
  · first | exact k1 _ hx | exact k2 _ hx
  · first | exact k2 _ hx | exact k1 _ hx
/-! ### What `encodeBlock` has, as `vcgen` leaves it -/
theorem huffEqual_rfl {d : huff0Scratch} : huffEqual d d := rfl
theorem eq_rfl {d : Slice UInt8} : encgo.eq d d := rfl
theorem previous_standing {t : Int64} {p : fseEncoder} (P : previous t p) : standing t p := P.1
theorem suits_equal {t : Int64} {l l' : fseEncoder} (S : suits t l sq) (E : equal l l') : suits t l' sq := by obtain rfl : l = l' := E; exact S
theorem able_ready (h : huffReady s) : able s := h.1
theorem no_seqs (q : sq.len = 0) : sq.data.size = 0 := by have := congrArg Int64.toInt q; rw [len_int] at this; exact Int.ofNat_inj.1 this
theorem some_seqs (q : ¬ sq.len = 0) : 1 ≤ (sq.data.size : Int) := Int.not_lt.1 fun h => q (Int64.toInt_inj.1 (by rw [len_int]; show _ = 0; omega))
theorem none_size (M : made org lits sq) (q : sq.len = 0) : (lits.data.size : Int) = org.data.size := by rw [(made_none M (no_seqs q)).1]
theorem lits_there {huff : Int64} {u v : Bool} {A : Prop} (h : (u && decide (0 < huff) && v) = true) (g : 0 < huff.toInt → 0 < (lits.data.size : Int) ∧ A) : ¬ lits.len = 0 := fun q => by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := (g (Int64.lt_iff_toInt_lt.1 h.1.2)).1
  have q := congrArg Int64.toInt q; rw [len_int] at q
  have q : (lits.data.size : Int) = 0 := q
  omega
theorem raw_or {high : Bool} (h : ((!high) = true ∧ ∃ v, xs = some v ∧ x = some { v with Reuse := 2 }) ∨
      ¬ (!high) = true ∧ ((fresh = true ∧ ∃ _ : Bool, ((¬ x = none ∧ able (x.getD default)) ∧ restored (xs.getD default) (x.getD default)) ∧ logs (xs.getD default) (x.getD default)) ∨ ¬ fresh = true ∧ x = xs))
    (hx : ¬ xs = none) (hr : huffReady (xs.getD default)) (U : undone s d (xs.getD default) fresh) : (¬ x = none ∧ huffReady (x.getD default)) ∧ ∀ t, ((hd s).standing (dt d)).Agrees t → ((hd (x.getD default)).standing none).Agrees t := by
  rcases h with ⟨-, v, rfl, rfl⟩ | ⟨-, h⟩
  · exact ⟨⟨nofun, ready_reuse (p := 2) (m := 0) hr⟩, unused_right⟩
  · have k := restored_or h hx rfl hr
    exact ⟨k.1, undone_right U k.2⟩
theorem sub_less {a b : Int64} (h : 0 ≤ b.toInt) (g : b.toInt ≤ a.toInt) : (a - b).toInt = a.toInt - b.toInt := by
  have := a.toInt_lt
  rw [Int64.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]
/-- The size in the header. -/
theorem sized_right {X : List Nat} {n : Nat} {size : Int64} (h : nb r = nb o ++ (le 3 n ++ X)) (c : ¬ size ≤ r.len - 3 - o.len) (z : size.toInt = (org.data.size : Int)) (z' : (org.data.size : Int) ≤ 131072) (ho : (o.data.size : Int) < 34359738368) :
    (conv (r.len - o.len) - 3 : UInt32).toNat = X.length ∧ X.length ≤ 2 ^ 17 ∧ (X.length : Int) < org.data.size := by
  have g := grown_size h
  have rl := len_int r; have ol := len_int o
  have b := r.size_lt
  have three : Int64.toInt 3 = 3 := rfl
  have e1 : (r.len - 3).toInt = (r.data.size : Int) - 3 := by rw [sub_less (by rw [three]; omega) (by rw [rl, three]; omega), rl, three]
  have e2 : (r.len - 3 - o.len).toInt = (X.length : Int) := by rw [sub_less (by rw [ol]; omega) (by rw [e1, ol]; omega), e1, ol]; omega
  rw [Int64.le_iff_toInt_le, e2, z] at c
  have e3 : (r.len - o.len).toInt = (X.length : Int) + 3 := by rw [sub_less (by rw [ol]; omega) (by rw [rl, ol]; omega), rl, ol]; omega
  have e4 : (conv (r.len - o.len) : UInt32).toNat = X.length + 3 := by rw [Sharing.conv_count (by omega) (by omega), e3]; omega
  refine ⟨?_, by omega, by omega⟩
  rw [UInt32.toNat_sub, e4]; show (2 ^ 32 - 3 + _) % 2 ^ 32 = _; omega
theorem after_o (ho : (o.data.size : Int) < 34359738368) : (o.len + 1).toInt = (o.data.size : Int) + 1 ∧ (o.len + 2).toInt = (o.data.size : Int) + 2 := by
  have ol := len_int o
  exact ⟨by rw [add_ok (by rw [ol]; exact ⟨by omega, by omega, by decide, by decide⟩), ol]; rfl, by rw [add_ok (by rw [ol]; exact ⟨by omega, by omega, by decide, by decide⟩), ol]; rfl⟩
end
end encgo
