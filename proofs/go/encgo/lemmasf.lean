import encgo.loads
import encgo.tail
/-! The bytes of a file: what the loop over its blocks keeps. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace encgo
section
variable {d : Option dict} {w : Int64} {src dst rest rest' todo res r2 out sofar lits r s : Slice UInt8} {sq : Slice seq} {reps : Slice UInt32} {split used fin : Bool} {S E : huff0Scratch} {dl : Option huff0Scratch} {l f m l' f' m' : fseEncoder}
/-- What `FromDict` is of a dictionary. -/
abbrev giv (d : Option dict) : Option FromDict := d.map fun d => (⟨d.litEnc.map hd, (fun | .ll => d.llEnc.bind kpo | .off => d.ofEnc.bind kpo | .ml => d.mlEnc.bind kpo), ⟨(d.offsets.data[0]!).toInt.toNat, (d.offsets.data[1]!).toInt.toNat, (d.offsets.data[2]!).toInt.toNat⟩, nb d.content⟩ : FromDict)
theorem between_iff : between d w src rest dst res S dl l f m ↔ ∃ done blocks, nb res = nb dst ++ blocks ∧ nb src = done ++ nb rest ∧ Between (giv d) w.toInt.toNat (rest.data.size = 0) blocks done (thinks S dl false l f m) := Iff.rfl
theorem found_iff : found d w sofar src lits sq reps split ↔ ∃ p, (split = true → p = pv reps) ∧ Found (giv d) w.toInt.toNat (nb sofar) p (nums sq) (nb lits) (nb src) := Iff.rfl
theorem blocks_iff : blocks d w src dst res ↔ ∃ out, nb res = nb dst ++ out ∧ ∀ a, Starts (giv d) a → ∃ b, Steps w.toInt.toNat a.hist.length true a out b ∧ b.hist = a.hist ++ nb src := Iff.rfl
theorem nb_drop {n : Nat} (z : s.data.size + n = r.data.size) (g : ∀ k : Nat, k < s.data.size → s.data[k]! = r.data[n + k]!) : nb s = (nb r).drop n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < s.data.size := by simpa using h1
  have q := g i hi
  rw [getElem!_pos s.data i hi, getElem!_pos r.data (n + i) (by omega)] at q
  simp [q]
theorem nb_take {n : Nat} (z : s.data.size = n) (h : n ≤ r.data.size) (g : ∀ k : Nat, k < s.data.size → s.data[k]! = r.data[k]!) : nb s = (nb r).take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < s.data.size := by simpa using h1
  have q := g i hi
  rw [getElem!_pos s.data i hi, getElem!_pos r.data i (by omega)] at q
  simp [q]
/-- The next block of what is left. -/
theorem todo_of {A : Sort _} {bs : Int64} (b0 : 0 < bs.toInt) (r0 : Int64.toInt 0 < (rest.data.size : Int))
    (h : (bs.toInt < (rest.data.size : Int) ∧ ∃ a : Slice UInt8, ((a.data.size : Int) = bs.toInt - Int64.toInt 0 ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = rest.data[(Int64.toInt 0).toNat + k]!) ∧ ∃ _ : A, todo = a) ∨ ¬ bs.toInt < (rest.data.size : Int) ∧ todo = rest) :
    nb todo = (nb rest).take todo.data.size ∧ 0 < todo.data.size ∧ (todo.data.size : Int) ≤ bs.toInt ∧ todo.data.size ≤ rest.data.size := by
  have o0 : Int64.toInt 0 = 0 := rfl
  have on : (Int64.toInt 0).toNat = 0 := rfl
  rw [o0] at r0
  rcases h with ⟨h, a, ⟨z, g⟩, -, rfl⟩ | ⟨h, rfl⟩
  · rw [o0] at z
    exact ⟨nb_take rfl (by omega) fun k hk => by have := g k hk; rwa [on, Nat.zero_add] at this, by omega, by omega, by omega⟩
  · exact ⟨by rw [List.take_of_length_le (by simp)], by omega, by omega, Nat.le_refl _⟩
theorem rest_of (T : nb todo = (nb rest).take todo.data.size) (t : todo.data.size ≤ rest.data.size) (z : (rest'.data.size : Int) = rest.data.size - todo.data.size) (g : ∀ k : Nat, k < rest'.data.size → rest'.data[k]! = rest.data[((todo.data.size : Int)).toNat + k]!) :
    nb rest = nb todo ++ nb rest' := by
  rw [nb_drop (s := rest') (n := todo.data.size) (r := rest) (by omega) (fun k hk => by have := g k hk; rwa [Int.toNat_natCast] at this)]
  conv => rhs; rw [T]
  exact (List.take_append_drop _ _).symm
theorem sofar_of {bl : List Nat} (h : nb res = nb dst ++ bl) (z : (sofar.data.size : Int) = res.data.size - dst.data.size) (g : ∀ k : Nat, k < sofar.data.size → sofar.data[k]! = res.data[((dst.data.size : Int)).toNat + k]!) : nb sofar = bl := by
  have n := congrArg List.length h
  rw [List.length_append, nb_len, nb_len] at n
  rw [nb_drop (s := sofar) (n := dst.data.size) (r := res) (by omega) (fun k hk => by have := g k hk; rwa [Int.toNat_natCast] at this), h, ← (show (nb dst).length = dst.data.size from nb_len), List.drop_left]
theorem between_first (B : begun d S dl l f m) (h : 0 < (src.data.size : Int)) : between d w src src dst dst S dl l f m :=
  between_iff.2 ⟨[], [], (List.append_nil _).symm, rfl, fun a q => by
    obtain ⟨b, x, y, z⟩ := Between.first (g := giv d) (w := w.toInt.toNat) (t := thinks S dl false l f m) B a q
    exact ⟨b, fun e => by omega, fun _ => y not_false, z⟩⟩
theorem between_last (B : between d w src rest dst res S dl l f m) (h : ¬ Int64.toInt 0 < (rest.data.size : Int)) : blocks d w src dst res := by
  obtain ⟨done, bl, h1, h2, B⟩ := between_iff.1 B
  have z : rest.data.size = 0 := by have : Int64.toInt 0 = 0 := rfl; omega
  have e : nb rest = [] := List.eq_nil_of_length_eq_zero (by rw [nb_len]; exact z)
  rw [e, List.append_nil] at h2
  exact blocks_iff.2 ⟨bl, h1, fun a q => by obtain ⟨b, x, -, y, -⟩ := B a q; exact ⟨b, x z, by rw [h2]; exact y⟩⟩
theorem between_makes (B : between d w src rest dst res S dl l f m) (h : Int64.toInt 0 < (rest.data.size : Int)) (F : found d w sofar todo lits sq reps split) (z : (sofar.data.size : Int) = res.data.size - dst.data.size)
    (g : ∀ k : Nat, k < sofar.data.size → sofar.data[k]! = res.data[((dst.data.size : Int)).toNat + k]!) : made todo lits sq ∧ (split = true → parsed reps todo lits sq) := by
  obtain ⟨done, bl, h1, h2, B⟩ := between_iff.1 B
  obtain ⟨p, hp, F⟩ := found_iff.1 F
  rw [sofar_of h1 z g] at F
  have n : ¬ rest.data.size = 0 := by have : Int64.toInt 0 = 0 := rfl; omega
  obtain ⟨sm, win, hist, r, M⟩ := Found.makes (fun a q => by obtain ⟨b, x, y, z⟩ := B a q; exact ⟨b, False.elim, fun _ => y n, z⟩) F
  refine ⟨⟨⟨win, hist, p, r, M⟩, fun k hk => ?_⟩, fun e => ⟨win, hist, r, by rw [hp e] at M; exact M⟩⟩
  have := sm (asNum sq.data[k]!) (List.mem_map.2 ⟨sq.data[k]!, by rw [getElem!_pos sq.data k hk]; exact Array.getElem_mem_toList hk, rfl⟩)
  exact this
/-- One turn. -/
theorem between_next (B : between d w src rest dst res S dl l f m) (h : Int64.toInt 0 < (rest.data.size : Int)) (F : found d w sofar todo lits sq reps split) (z : (sofar.data.size : Int) = res.data.size - dst.data.size)
    (g : ∀ k : Nat, k < sofar.data.size → sofar.data[k]! = res.data[((dst.data.size : Int)).toNat + k]!) (P : splits fin split S dl E used l f m l' f' m' reps todo lits sq default out) (W : waits S dl false) (R : nb rest = nb todo ++ nb rest')
    (L : fin = true ↔ rest'.data.size = 0) (win : todo.data.size ≤ min w.toInt.toNat (2 ^ 17)) (a1 : r2.data.size = res.data.size + out.data.size) (a2 : ∀ k : Nat, r2.data[k]! = if k < res.data.size then res.data[k]! else out.data[k - res.data.size]!) :
    between d w src rest' dst r2 E none l' f' m' := by
  obtain ⟨done, bl, h1, h2, B⟩ := between_iff.1 B
  obtain ⟨p, hp, F⟩ := found_iff.1 F
  rw [sofar_of h1 z g] at F
  have n : ¬ rest.data.size = 0 := by have : Int64.toInt 0 = 0 := rfl; omega
  obtain ⟨o, e, P⟩ := splits_iff.1 P
  have e : nb out = o := e
  have N := Between.next (last := fin) (fun a q => by obtain ⟨b, x, y, z⟩ := B a q; exact ⟨b, False.elim, fun _ => y n, z⟩) F (fun x => P w.toInt.toNat x p hp) W (by rw [nb_len]; exact win)
  refine between_iff.2 ⟨done ++ nb todo, bl ++ o, ?_, by rw [h2, R, List.append_assoc], fun a q => ?_⟩
  · have := fencgo.append_nats a1 a2
    show fencgo.nats r2 = _
    rw [this, ← List.append_assoc, ← h1, ← e]
  · obtain ⟨b, x, y, zz⟩ := N a q
    exact ⟨b, fun c => x (L.2 c), fun c => y (mt L.1 c), zz⟩
/-- The block that the match finder left, with its mark for the last one. -/
theorem marked {x b : Option blockEnc} (h : (r.len = 0 ∧ ∃ v, b = some v ∧ x = some { v with last := true }) ∨ ¬ r.len = 0 ∧ x = b) (g : ¬ b = none) (e : (b.getD default).last = true ↔ False) :
    ¬ x = none ∧ (x.getD default).dictMargin = (b.getD default).dictMargin ∧ ((x.getD default).last = true ↔ r.data.size = 0) := by
  have k := len_int r
  rcases h with ⟨z, v, rfl, rfl⟩ | ⟨z, rfl⟩
  · rw [z] at k
    exact ⟨by simp, rfl, ⟨fun _ => by have : Int64.toInt 0 = 0 := rfl; omega, fun _ => rfl⟩⟩
  · exact ⟨g, rfl, ⟨fun w => (e.1 w).elim, fun w => absurd (Int64.toInt_inj.1 (by rw [k, w]; rfl)) z⟩⟩
theorem win_of {bs : Int64} (a : (todo.data.size : Int) ≤ bs.toInt) (b : todo.data.size ≤ rest.data.size) (c : bs.toInt ≤ 131072) (e : (src.data.size : Int) ≤ w.toInt ∨ bs.toInt ≤ w.toInt) (g : (rest.data.size : Int) ≤ src.data.size) : todo.data.size ≤ min w.toInt.toNat (2 ^ 17) := by
  omega
theorem one_win {bs : Int64} (a : (src.data.size : Int) ≤ bs.toInt) (c : bs.toInt ≤ 131072) (e : (src.data.size : Int) ≤ w.toInt ∨ bs.toInt ≤ w.toInt) : src.data.size ≤ min w.toInt.toNat (2 ^ 17) := by omega
theorem waits_none : waits S none false := fun n => absurd rfl n
/-- The only block. -/
theorem one_block (B : begun d S dl l f m) (F : found d w (default : Slice UInt8) src lits sq reps split) (P : splits fin split S dl E used l f m l' f' m' reps src lits sq dst res) (L : fin = true) (W : waits S dl false)
    (win : src.data.size ≤ min w.toInt.toNat (2 ^ 17)) : blocks d w src dst res := by
  obtain ⟨p, hp, F⟩ := found_iff.1 F
  obtain ⟨o, e, P⟩ := splits_iff.1 P
  subst L
  have N := Between.next (last := true) (Between.first B) (show Found (giv d) w.toInt.toNat [] p (nums sq) (nb lits) (nb src) from F) (fun x => P w.toInt.toNat x p hp) W (by rw [nb_len]; exact win)
  refine blocks_iff.2 ⟨o, e, fun a q => ?_⟩
  obtain ⟨b, x, -, y, -⟩ := N a q
  exact ⟨b, x rfl, y⟩
/-- A block without its beginning is made by its sequences. -/
theorem one_makes (B : begun d S dl l f m) (F : found d w (default : Slice UInt8) src lits sq reps split) : made src lits sq ∧ (split = true → parsed reps src lits sq) := by
  obtain ⟨p, hp, F⟩ := found_iff.1 F
  obtain ⟨sm, win, hist, r, M⟩ := Found.makes (Between.first (g := giv d) (w := w.toInt.toNat) (t := thinks S dl false l f m) B) (show Found (giv d) w.toInt.toNat [] p (nums sq) (nb lits) (nb src) from F)
  refine ⟨⟨⟨win, hist, p, r, M⟩, fun k hk => ?_⟩, fun e => ⟨win, hist, r, by rw [hp e] at M; exact M⟩⟩
  exact sm (asNum sq.data[k]!) (List.mem_map.2 ⟨sq.data[k]!, by rw [getElem!_pos sq.data k hk]; exact Array.getElem_mem_toList hk, rfl⟩)
/-! ### The file -/
theorem nothing_of {d1 : Slice UInt8} {h1 h2 h3 : blockHeader} (F : framed ⟨0, 1024, true, false, 0⟩ dst d1) (x1 : sizeSet 0 h1 0) (x2 : typeSet h1 h2 0) (x3 : lastSet h2 h3 true) (y : behind d1 r h3) : nothing dst r := by
  obtain ⟨head, e, H⟩ := F
  have x1 := x1 0 0 0 (by decide) (by decide) (by decide) rfl
  have x2 := x2 0 0 0 (by decide) (by decide) (by decide) x1
  have x3 := x3 0 0 0 (by decide) (by decide) (by decide) x2
  have y : nb r = nb d1 ++ le 3 h3.toNat := y
  have e : nb d1 = nb dst ++ head := e
  refine ⟨head ++ top true 0 0, ?_, fun d => File.none (by simpa using H)⟩
  show nb r = _
  rw [y, e, List.append_assoc, x3]; rfl
theorem conv_win {w : Int32} (h : 0 ≤ w.toInt) : (conv w : UInt32).toNat = w.toInt.toNat := by
  have := w.toInt_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  rw [UInt32.toNat_ofNat']; omega
/-- What `EncodeAll` has written behind the last step. -/
theorem written_of {o : encoderOptions} {single : Bool} {id : UInt32} {most win : Int32} {window : Int64} {h1 h2 h3 : Slice UInt8} (s : single = match o.single with | none => decide (1024 < src.data.size ∧ (src.data.size : Int) ≤ o.windowSize.toInt) | some b => b)
    (i : id.toNat = (d.map fun d => d.id.toNat).getD 0) (sp : spans most src.len win) (mo : o.windowSize.toInt = most.toInt) (ww : window.toInt = if single then (src.data.size : Int) else win.toInt)
    (F : framed ⟨conv src.len, conv win, single, o.crc, id⟩ dst h1) (B : blocks d window src h1 h2) (C : o.crc = true ∧ joined h2 h3 src ∨ ¬ o.crc = true ∧ h3 = h2)
    (P : 0 < o.pad.toInt ∧ skipped h3 r ∨ ¬ 0 < o.pad.toInt ∧ r = h3) : written o d src dst r := by
  obtain ⟨head, e1, H⟩ := F
  obtain ⟨out, e2, B⟩ := blocks_iff.1 B
  have e1 : nb h1 = nb dst ++ head := e1
  have w0 : 0 ≤ win.toInt := by obtain ⟨-, k, -, -, e⟩ := sp; rw [e]; exact Int.le_of_lt (Int.pow_pos (by decide))
  have wn := sp.1
  rw [len_int, Int.toNat_natCast] at wn
  have hh : (⟨if single then (conv src.len : UInt64).toNat else (conv win : UInt32).toNat, if single = false ∧ (conv src.len : UInt64).toNat < 256 then none else some (conv src.len : UInt64).toNat, id.toNat, o.crc⟩ : Head) =
      Zstd.Written.asked o.windowSize.toInt.toNat ((d.map fun d => d.id.toNat).getD 0) o.crc (match o.single with | none => decide (1024 < src.data.size ∧ (src.data.size : Int) ≤ o.windowSize.toInt) | some b => b) src.data.size := by
    rw [Bridge.conv_len, conv_win w0, i, ← s, mo]
    unfold Zstd.Written.asked
    congr 2
    omega
  have hw : (Zstd.Written.asked o.windowSize.toInt.toNat ((d.map fun d => d.id.toNat).getD 0) o.crc (match o.single with | none => decide (1024 < src.data.size ∧ (src.data.size : Int) ≤ o.windowSize.toInt) | some b => b) src.data.size).window = window.toInt.toNat := by
    rw [← hh, ww]
    show (if single then _ else _) = _
    rw [Bridge.conv_len, conv_win w0]
    cases single <;> simp
  have H : Heads _ head := hh ▸ H
  obtain ⟨skip, e4, S⟩ : ∃ skip, nb r = nb h3 ++ skip ∧ (skip = [] ∨ ¬ o.pad.toInt = 0 ∧ Skippable skip) := by
    rcases P with ⟨p, skip, e, S⟩ | ⟨-, rfl⟩
    · exact ⟨skip, e, S.imp (fun x => x) fun S => ⟨by omega, S⟩⟩
    · exact ⟨[], (List.append_nil _).symm, .inl rfl⟩
  have e3 : nb h3 = nb h2 ++ if o.crc then le 4 (sum64 (nb src)) else [] := by
    rcases C with ⟨c, e⟩ | ⟨c, rfl⟩
    · simp only [c, if_true]; exact e
    · simp only [c, Bool.false_eq_true, if_false, List.append_nil]
  refine ⟨_, ?_, File.of (sum := sum64) (bare := o.pad.toInt = 0) (org := nb src) (blocks := out) H (fun n h => ?_) (fun a q => by have B := B a q; rw [← hw] at B; exact B) S⟩
  · show nb r = nb dst ++ _
    rw [e4, e3, e2, e1]; simp only [List.append_assoc]; rfl
  · unfold Zstd.Written.asked at h
    simp only at h
    rw [nb_len]
    split at h <;> simp_all
theorem empty_src (h : src.len = 0) : (src.data.size : Int) = 0 := by rw [← len_int, h]; rfl
theorem some_src (h : ¬ src.len = 0) : 0 < (src.data.size : Int) := by
  have := len_int src
  have : ¬ src.data.size = 0 := fun e => h (Int64.toInt_inj.1 (by rw [this, e]; rfl))
  omega
theorem windowed_of {most win : Int32} {n : Int64} (h : spans most n win) : windowed (conv win) := by
  obtain ⟨-, k, k1, k2, e⟩ := h
  have c : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  have w0 : 0 ≤ win.toInt := by rw [e]; exact Int.le_of_lt (Int.pow_pos (by decide))
  exact ⟨k, k1, by omega, by rw [conv_win w0]; omega⟩
/-- The window in Go's numbers. -/
theorem window_is {most win : Int32} {window : Int64} {single : Bool} (h : spans most src.len win) (g : single = true ∧ window = src.len ∨ ¬ single = true ∧ window = conv (conv win : UInt32)) :
    window.toInt = if single then (src.data.size : Int) else win.toInt := by
  obtain ⟨-, k, -, -, e⟩ := h
  have c : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  have w0 : 0 ≤ win.toInt := by rw [e]; exact Int.le_of_lt (Int.pow_pos (by decide))
  have w := conv_win w0
  have l := win.toInt_lt
  rcases g with ⟨rfl, rfl⟩ | ⟨g, rfl⟩
  · exact len_int src
  · simp only [g, Bool.false_eq_true, ite_false]
    show (Int64.ofInt ((conv win : UInt32).toNat : Int)).toInt = _
    rw [Int64.toInt_ofInt_of_le] <;> omega
/-- The window has the whole input, or a block of it. -/
theorem window_ok {most win : Int32} {window bs ws : Int64} {single : Bool} (h : spans most src.len win) (g : single = true ∧ window = src.len ∨ ¬ single = true ∧ window = conv (conv win : UInt32)) (m : ws.toInt = most.toInt) (b : bs.toInt ≤ ws.toInt) :
    (src.data.size : Int) ≤ window.toInt ∨ bs.toInt ≤ window.toInt := by
  have W := window_is h g
  cases single
  · simp only [Bool.false_eq_true, ite_false] at W
    have e := h.1
    rw [len_int, Int.toNat_natCast] at e
    split at e
    · have := Nat.lt_log2_self (n := src.data.size)
      exact .inl (by omega)
    · exact .inr (by omega)
  · simp only [ite_true] at W
    exact .inl (by omega)
theorem single_none {P : Prop} {x : Bool} {ws : Int64} (h : (none : Option Bool).isSome = true ∧ P ∨ ¬ (none : Option Bool).isSome = true ∧ x = decide ((src.data.size : Int) ≤ ws.toInt ∧ Int64.toInt 1024 < (src.data.size : Int))) :
    x = decide (1024 < src.data.size ∧ (src.data.size : Int) ≤ ws.toInt) := by
  have k : Int64.toInt 1024 = 1024 := rfl
  rcases h with ⟨h, -⟩ | ⟨-, rfl⟩
  · cases h
  · rw [k]; exact decide_eq_decide.2 ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
theorem single_some {P : Prop} {x b : Bool} (h : (some b).isSome = true ∧ b = x ∨ ¬ (some b).isSome = true ∧ P) : x = b := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h.symm
  · exact absurd rfl h
theorem id_none {P : Prop} {x : UInt32} (h : (none : Option dict).isSome = true ∧ P ∨ ¬ (none : Option dict).isSome = true ∧ x = 0) : x.toNat = 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, rfl⟩
  · cases h
  · rfl
theorem id_some {P : Prop} {e : dict} {x : UInt32} (h : (some e).isSome = true ∧ (∃ a, e = a ∧ x = a.id) ∨ ¬ (some e).isSome = true ∧ P) : x.toNat = e.id.toNat := by
  rcases h with ⟨-, _, rfl, rfl⟩ | ⟨h, -⟩
  · rfl
  · exact absurd rfl h
theorem crc_of {c : Bool} {a b : Slice UInt8} {P : Prop} (h : c = true ∧ joined a b src ∧ P ∨ ¬ c = true ∧ b = a) : c = true ∧ joined a b src ∨ ¬ c = true ∧ b = a := h.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => h)
theorem crc_size {c : Bool} {a b : Slice UInt8} (h : c = true ∧ joined a b src ∧ (b.data.size : Int) = a.data.size + 4 ∨ ¬ c = true ∧ b = a) : (b.data.size : Int) ≤ a.data.size + 4 := by
  rcases h with ⟨-, -, h⟩ | ⟨-, rfl⟩ <;> omega
theorem pad_of {p : Int64} {a b : Slice UInt8} {Q : Int64 → Prop} {R : Prop} (h : Int64.toInt 0 < p.toInt ∧ (∃ n : Int64, (Q n ∧ ((a.data.size : Int) + n.toInt).tmod p.toInt = 0) ∧ ∃ (r : Slice UInt8) (_ : Option Err), skipped a r ∧ (r.data.size : Int) = a.data.size + n.toInt ∧ R ∧ b = r) ∨
    ¬ Int64.toInt 0 < p.toInt ∧ b = a) : (0 < p.toInt ∧ skipped a b ∨ ¬ 0 < p.toInt ∧ b = a) ∧ (0 < p.toInt → (b.data.size : Int).tmod p.toInt = 0) := by
  have o : Int64.toInt 0 = 0 := rfl
  rw [o] at h
  rcases h with ⟨p0, n, ⟨-, m⟩, _, _, s, z, -, rfl⟩ | ⟨p0, rfl⟩
  · exact ⟨.inl ⟨p0, s⟩, fun _ => by rw [z]; exact m⟩
  · exact ⟨.inr ⟨p0, rfl⟩, fun h => absurd h p0⟩
theorem or_both {C P : Prop} (h : C ∧ P ∨ ¬ C ∧ P) : P := h.elim (·.2) (·.2)
/-- An empty input. -/
theorem empty_out {z : Bool} {out : Slice UInt8} (h : z = true ∧ (∃ a : Slice UInt8, (framed ⟨0, 1024, true, false, 0⟩ dst a ∧ (a.data.size : Int) ≤ dst.data.size + 18) ∧ ∃ x : Option blockHeader, (¬ x = none ∧ sizeSet 0 (x.getD default) 0) ∧ ∃ y : Option blockHeader, (¬ y = none ∧ typeSet (x.getD default) (y.getD default) 0) ∧
    ∃ v : Option blockHeader, (¬ v = none ∧ lastSet (y.getD default) (v.getD default) true) ∧ ∃ b, behind a b (v.getD default) ∧ out = b) ∨ ¬ z = true ∧ out = dst) : (¬ z = true → eq out dst) ∧ (z = true → nothing dst out) := by
  rcases h with ⟨h, a, ⟨F, -⟩, x, ⟨-, x1⟩, y, ⟨-, x2⟩, v, ⟨-, x3⟩, _, B, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨fun g => absurd h g, fun _ => nothing_of F x1 x2 x3 B⟩
  · exact ⟨fun _ => eq_rfl, fun g => absurd g h⟩
/-- What encode gives back of its memory for parts. -/
theorem kept_usable {s s' : Option blockSplit} {k k' : Option splitSaved} (h : (¬ s = none ∧ ¬ k = none) ∧ able (k.getD default).litPrev → (¬ s' = none ∧ ¬ k' = none) ∧ able (k'.getD default).litPrev) (h1 : ¬ s = none) (h2 : ¬ k = none) (h3 : able (k.getD default).litPrev) :
    ¬ s' = none ∧ ¬ k' = none ∧ able (k'.getD default).litPrev := ⟨(h ⟨⟨h1, h2⟩, h3⟩).1.1, (h ⟨⟨h1, h2⟩, h3⟩).1.2, (h ⟨⟨h1, h2⟩, h3⟩).2⟩
theorem kept_usable' {s' : Option blockSplit} {k : splitSaved} {k' : Option splitSaved} (h : able k.litPrev → (¬ s' = none ∧ ¬ k' = none) ∧ able (k'.getD default).litPrev) (h1 : able k.litPrev) : ¬ s' = none ∧ ¬ k' = none ∧ able (k'.getD default).litPrev := ⟨(h h1).1.1, (h h1).1.2, (h h1).2⟩
end
end encgo
