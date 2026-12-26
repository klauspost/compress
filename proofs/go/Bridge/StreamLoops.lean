import Bridge.CodedFacts
import Bridge.WrittenBits
import Bridge.HuffLoop4
import Bridge.WeightFacts
/-! What holds in the loops of huff0's `compress1xDo` and `compress4X`. -/
namespace Zstd.Written
open Zstd.Huff
/-- `out` begins with `dst`. What follows, up to `pos`, and the `nb` bits in `c` are what a decoder needs for `rest`. -/
def Writing (dst out : List Nat) (c nb pos : Nat) (rest lens : List Nat) (L : Nat) : Prop :=
  dst.length ≤ pos ∧ pos ≤ out.length ∧ out.take dst.length = dst ∧ (⟨c, nb, (out.take pos).drop dst.length⟩ : Bits).Ok ∧
  ∀ T, Reads T lens L → Decodes T (⟨c, nb, (out.take pos).drop dst.length⟩ : Bits).all (⟨c, nb, (out.take pos).drop dst.length⟩ : Bits).at rest
/-- A size, as two bytes. -/
def two (n : Nat) : List Nat := [n % 256, n / 256]
/-- `out` is `dst`, the sizes of the first `i` streams, but not of the last of four, zeros up to six bytes, and the streams. Stream `j` has the bytes of `src` from `n * j` on. -/
def Quarters (dst src rest out lens : List Nat) (L n i : Nat) : Prop := rest = src.drop (n * i) ∧ ∃ ps : List (List Nat), ps.length = i ∧
  out = dst ++ ((ps.take 3).flatMap fun p => two p.length) ++ List.replicate (6 - 2 * min i 3) 0 ++ ps.flatten ∧
  ∀ j, j < i → (ps.getD j []).length ≤ 65535 ∧ (∀ b ∈ ps.getD j [], b < 256) ∧ (ps.getD j []).getLastD 0 ≠ 0 ∧
    ∀ T, Reads T lens L → Decodes T (stream (ps.getD j [])) (start (ps.getD j [])) ((src.drop (n * j)).take n)
variable {dst out new rest src lens vals bs : List Nat} {c nb pos L a b n v N p : Nat} {T : Table}
theorem Writing.start : Writing dst dst 0 0 dst.length [] lens L := by
  have e : (dst.take dst.length).drop dst.length = [] := by simp
  refine ⟨Nat.le_refl _, Nat.le_refl _, List.take_length, ?_, fun T _ => ?_⟩
  · rw [e]; exact ⟨by decide, fun x hx => nomatch hx⟩
  · rw [e]; exact empty
theorem put_small (h : v < 2 ^ n) : put N p v n = N + v * 2 ^ p := by unfold put; rw [Nat.mod_eq_of_lt h]
/-- Bits that are put together first, and then behind others. -/
theorem put_put (ha : a < 2 ^ n) {m : Nat} : put (put N p a n) (p + n) b m = put N p (put a n b m) (n + m) := by
  rw [put_small ha, put_small (put_lt ha)]; unfold put
  rw [Nat.add_mul, Nat.pow_add, Nat.mul_assoc (b % 2 ^ m), Nat.mul_comm (2 ^ n), Nat.add_assoc]
/-- One symbol more. -/
theorem Writing.sym (h : Writing dst out c nb pos rest lens L) (k : Code lens vals L) (hb : b < lens.length ∧ lens.getD b 0 ≠ 0) (hs : lens.getD b 0 < 256) :
    Writing dst out (put c nb (vals.getD b 0) (lens.getD b 0)) (nb + lens.getD b 0) pos (b :: rest) lens L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a1, a2, a3⟩ := Bits.Added.all (w := ⟨c, nb, (out.take pos).drop dst.length⟩) (w' := ⟨put c nb (vals.getD b 0) (lens.getD b 0), nb + lens.getD b 0, (out.take pos).drop dst.length⟩) (v := vals.getD b 0) (n := lens.getD b 0) ⟨rfl, rfl, rfl⟩ h4
  refine ⟨h1, h2, h3, a1, fun T r => ?_⟩
  rw [a2, a3, put_small (k.code b hb.1 hb.2).1]
  exact push k r hb hs h4.lt (h5 T r)
/-- The full bytes go to the output. -/
theorem Writing.flush (h : Writing dst out c nb pos rest lens L) {out' : List Nat} (hl : out'.length = out.length) (hp : pos + nb / 8 ≤ out.length)
    (e : out'.take (pos + nb / 8) = out.take pos ++ bytes c (nb / 8)) : Writing dst out' (c / 2 ^ (8 * (nb / 8))) (nb % 8) (pos + nb / 8) rest lens L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have lp : (out.take pos).length = pos := by rw [List.length_take]; omega
  have e' : (out'.take (pos + nb / 8)).drop dst.length = (out.take pos).drop dst.length ++ bytes c (nb / 8) := by rw [e, List.drop_append_of_le_length (by omega)]
  obtain ⟨m1, m2, m3⟩ := Bits.Moved.all (Bits.moved_of (w := ⟨c, nb, (out.take pos).drop dst.length⟩) (w' := ⟨c / 2 ^ (8 * (nb / 8)), nb % 8, (out'.take (pos + nb / 8)).drop dst.length⟩)
    (k := nb / 8) (by show 8 * (nb / 8) ≤ nb; omega) e' (by show nb % 8 = nb - 8 * (nb / 8); omega) rfl) h4
  refine ⟨by omega, by omega, ?_, m1, fun T r => by rw [m2, m3]; exact h5 T r⟩
  have : out'.take dst.length = (out'.take (pos + nb / 8)).take dst.length := by rw [List.take_take]; congr 1; omega
  rw [this, e, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left h1, h3]
/-- The output gets another buffer. -/
theorem Writing.keep (h : Writing dst out c nb pos rest lens L) {out' : List Nat} (hl : pos ≤ out'.length) (e : out'.take pos = out.take pos) : Writing dst out' c nb pos rest lens L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, hl, ?_, by rw [e]; exact h4, by rw [e]; exact h5⟩
  have : out'.take dst.length = (out'.take pos).take dst.length := by rw [List.take_take]; congr 1; omega
  rw [this, e, List.take_take, Nat.min_eq_left h1, h3]
theorem decodes_mark {l : List Nat} (d : Decodes T N p l) : Decodes T (N + 2 ^ p) p l := by
  have e : N + 2 ^ p = N + 1 * 2 ^ p := by omega
  refine ⟨fun i hi => ?_, by rw [e, pos_add]; exact d.2⟩
  rw [e, sym_add, pos_add, peek_add (pos_le i)]; exact d.1 i hi
/-- The last byte of a stream. -/
theorem last_byte (hb : ∀ b ∈ bs, b < 256) (h0 : 0 < bs.length) : bs.getLastD 0 = stream bs / 2 ^ (8 * (bs.length - 1)) := by
  have s := stream_byte hb (bs.length - 1)
  have lt := stream_lt hb
  rw [Nat.mod_eq_of_lt] at s
  · rw [s, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; rwa [show 8 * 1 + 8 * (bs.length - 1) = 8 * bs.length by omega]
/-- The one bit behind a stream is where a decoder starts. -/
theorem mark (hN : N < 2 ^ p) (hb : ∀ b ∈ bs, b < 256) (hs : stream bs = N + 2 ^ p) (hl : bs.length = p / 8 + 1) : bs.getLastD 0 ≠ 0 ∧ start bs = p := by
  have l := last_byte hb (by omega)
  rw [hs, hl, Nat.add_sub_cancel] at l
  have ep : 2 ^ p = 2 ^ (p % 8) * 2 ^ (8 * (p / 8)) := by rw [← Nat.pow_add]; congr 1; omega
  have hd : N / 2 ^ (8 * (p / 8)) < 2 ^ (p % 8) := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← ep]; exact hN
  rw [ep, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)] at l
  have key : ∀ m K : Nat, 0 < K → m < K → m + K ≠ 0 ∧ K ≤ m + K ∧ m + K < K * 2 := fun m K _ _ => by omega
  obtain ⟨k1, k2, k3⟩ := key _ _ (Nat.two_pow_pos (p % 8)) hd
  have g : Nat.log2 (bs.getLastD 0) = p % 8 := by
    rw [l]
    exact (Nat.log2_eq_iff k1).2 ⟨k2, by rw [Nat.pow_succ]; exact k3⟩
  exact ⟨by rw [l]; exact k1, by unfold start; rw [g, hl]; omega⟩
/-- What `close` makes of it. -/
theorem Writing.close (h : Writing dst out c nb pos src lens L) (e : new = out.take pos ++ bytes (put c nb 1 1) ((nb + 8) / 8)) :
    Streamed dst new src lens L ∧ new.length = pos + nb / 8 + 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have lp : (out.take pos).length = pos := by rw [List.length_take]; omega
  obtain ⟨a1, a2, a3⟩ := Bits.Added.all (w := ⟨c, nb, (out.take pos).drop dst.length⟩) (w' := ⟨put c nb 1 1, nb + 1, (out.take pos).drop dst.length⟩) (v := 1) (n := 1) ⟨rfl, rfl, rfl⟩ h4
  obtain ⟨b1, b2, b3⟩ := a1.aligned (l := (out.take pos).drop dst.length ++ bytes (put c nb 1 1) ((nb + 8) / 8)) rfl
  have split : out.take pos = dst ++ (out.take pos).drop dst.length := by
    conv => lhs; rw [← List.take_append_drop dst.length (out.take pos), List.take_take, Nat.min_eq_left h1, h3]
  have at1 : (⟨c, nb, (out.take pos).drop dst.length⟩ : Bits).at + 1 = 8 * (pos - dst.length) + nb + 1 := by unfold Bits.at; simp only [List.length_drop, lp]
  have ln := b3
  rw [a2] at b3
  have b2 := b2.trans (a3.trans ((put_small (by decide)).trans (by rw [Nat.one_mul])))
  obtain ⟨m1, m2⟩ := mark h4.lt b1 b2 (by rw [b3]; omega)
  refine ⟨⟨_, by rw [e]; conv => lhs; rw [split, List.append_assoc], b1, m1, fun T r => ?_⟩, by rw [e, List.length_append, lp, bytes_length]; omega⟩
  rw [b2, m2]; exact decodes_mark (h5 T r)
/-- Four symbols more, put together first. -/
theorem Writing.four (h : Writing dst out c nb pos rest lens L) (k : Code lens vals L) (hs : ∀ x, lens.getD x 0 < 256) {b1 b2 b3 b4 : Nat}
    (h1 : b1 < lens.length ∧ lens.getD b1 0 ≠ 0) (h2 : b2 < lens.length ∧ lens.getD b2 0 ≠ 0) (h3 : b3 < lens.length ∧ lens.getD b3 0 ≠ 0) (h4 : b4 < lens.length ∧ lens.getD b4 0 ≠ 0) :
    Writing dst out (put c nb (put (put (put (vals.getD b1 0) (lens.getD b1 0) (vals.getD b2 0) (lens.getD b2 0)) (lens.getD b1 0 + lens.getD b2 0) (vals.getD b3 0) (lens.getD b3 0))
      (lens.getD b1 0 + lens.getD b2 0 + lens.getD b3 0) (vals.getD b4 0) (lens.getD b4 0)) (lens.getD b1 0 + lens.getD b2 0 + lens.getD b3 0 + lens.getD b4 0))
      (nb + (lens.getD b1 0 + lens.getD b2 0 + lens.getD b3 0 + lens.getD b4 0)) pos (b4 :: b3 :: b2 :: b1 :: rest) lens L := by
  have q1 := (k.code b1 h1.1 h1.2).1
  have g := (((h.sym k h1 (hs _)).sym k h2 (hs _)).sym k h3 (hs _)).sym k h4 (hs _)
  rw [put_put q1, Nat.add_assoc nb, put_put (put_lt q1), Nat.add_assoc nb, put_put (put_lt (put_lt q1)), Nat.add_assoc nb] at g
  exact g
/-! Four streams. -/
theorem Quarters.start {n : Nat} : Quarters dst src src (dst ++ [0, 0, 0, 0, 0, 0]) lens L n 0 :=
  ⟨by simp, [], rfl, by simp [List.replicate], fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem set_two (A R : List Nat) (x y a b : Nat) : ((A ++ x :: y :: R).set A.length a).set (A.length + 1) b = A ++ a :: b :: R := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.set_append_right _ _ (Nat.le_succ _), show A.length.succ - A.length = 1 by omega]; rfl
theorem two_length (ps : List (List Nat)) : (ps.flatMap fun p => two p.length).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; show 2 + _ = _; omega
theorem Quarters.next {n i : Nat} (h : Quarters dst src rest out lens L n i) (hi : i < 4) (s : Streamed out new (rest.take n) lens L) (hl : new.length ≤ out.length + 65535) {new' : List Nat}
    (e : new' = if i < 3 then (new.set (dst.length + 2 * i) ((new.length - out.length) % 256)).set (dst.length + 2 * i + 1) ((new.length - out.length) / 256) else new) :
    Quarters dst src (rest.drop n) new' lens L n (i + 1) := by
  obtain ⟨h1, ps, h2, h3, h4⟩ := h
  obtain ⟨bs, s1, s2, s3, s4⟩ := s
  have lb : new.length - out.length = bs.length := by rw [s1, List.length_append]; omega
  refine ⟨by rw [h1, List.drop_drop]; congr 1, ps ++ [bs], by simp [h2], ?_, fun j hj => ?_⟩
  · rw [e, lb]
    rcases Nat.lt_or_ge i 3 with q | q
    · rw [ite_eq_left q, s1, h3, Nat.min_eq_left (by omega), show 6 - 2 * i = 6 - 2 * (i + 1) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, Nat.min_eq_left (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega)]
      have la : (dst ++ ps.flatMap fun p => two p.length).length = dst.length + 2 * i := by rw [List.length_append, two_length, h2]
      have r := set_two (dst ++ ps.flatMap fun p => two p.length) (List.replicate (6 - 2 * (i + 1)) 0 ++ ps.flatten ++ bs) 0 0 (bs.length % 256) (bs.length / 256)
      rw [la] at r
      simp only [List.append_assoc, List.cons_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, two, List.nil_append, List.flatten_append, List.flatten_cons, List.flatten_nil] at r ⊢
      exact r
    · obtain rfl : i = 3 := by omega
      rw [ite_eq_right (by omega), s1, h3, List.take_append_of_le_length (by omega)]
      simp
  · rcases Nat.lt_or_ge j i with q | q
    · rw [show (ps ++ [bs]).getD j [] = ps.getD j [] by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < ps.length by omega)]]
      exact h4 j q
    · obtain rfl : j = i := by omega
      rw [show (ps ++ [bs]).getD j [] = bs by rw [← h2]; simp [List.getD_eq_getElem?_getD]]
      exact ⟨by omega, s2, s3, by rw [h1] at s4; exact s4⟩
theorem Quarters.done (h : Quarters dst src rest out lens L ((src.length + 3) / 4) 4) (hs : 12 ≤ src.length) : Streamed4 dst out src lens L := by
  obtain ⟨-, ps, h2, h3, h4⟩ := h
  match ps, h2 with
  | [p0, p1, p2, p3], _ =>
    have g0 := h4 0 (by decide); have g1 := h4 1 (by decide); have g2 := h4 2 (by decide); have g3 := h4 3 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at g0 g1 g2 g3
    have two_eq : ∀ m, m % 256 + 256 * (m / 256) = m := fun m => by omega
    have e : out = dst ++ (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) := by
      rw [h3]; simp [two]
    have f1 : from4 (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) 1 = 6 + p0.length := by simp [from4, two_eq]
    have f2 : from4 (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) 2 = 6 + p0.length + p1.length := by
      rw [from4, f1]; simp [two_eq]
    have f3 : from4 (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) 3 = 6 + p0.length + p1.length + p2.length := by
      rw [from4, f2]; simp [two_eq]
    refine ⟨by omega, _, e, ?_, fun T r => ?_⟩
    · intro b hb
      simp only [List.mem_cons, List.mem_append] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | q | q | q | q
      any_goals omega
      · exact g0.2.1 b q
      · exact g1.2.1 b q
      · exact g2.2.1 b q
      · exact g3.2.1 b q
    · have l3 : 0 < p3.length := List.length_pos_iff.2 fun z => g3.2.2.1 (by rw [z]; rfl)
      have pt (j : Nat) (p A B : List Nat) (he : p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3))) = A ++ (p ++ B)) (a b : Nat) (ha : a = A.length) (hb : b = A.length + p.length) :
          ((p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))).drop a).take (b - a) = p := by
        rw [he, ha, List.drop_left, show b - A.length = p.length by omega, List.take_left]
      refine ⟨⟨by rw [f3]; simp; omega, by unfold every; omega⟩, fun i hi => ?_⟩
      match i, hi with
      | 0, _ =>
        have q : part (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) 0 = p0 := by
          unfold part; rw [ite_eq_left (by decide), f1]; exact pt 0 p0 [_, _, _, _, _, _] _ rfl _ _ rfl rfl
        rw [q]; exact ⟨g0.2.2.1, g0.2.2.2 T r⟩
      | 1, _ =>
        have q : part (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) 1 = p1 := by
          unfold part; rw [ite_eq_left (by decide), f1, f2]; exact pt 1 p1 ([p0.length % 256, p0.length / 256, p1.length % 256, p1.length / 256, p2.length % 256, p2.length / 256] ++ p0) (p2 ++ p3) (by simp) _ _ (by simp; omega) (by simp; omega)
        rw [q]; exact ⟨g1.2.2.1, g1.2.2.2 T r⟩
      | 2, _ =>
        have q : part (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) 2 = p2 := by
          unfold part; rw [ite_eq_left (by decide), f2, f3]; exact pt 2 p2 ([p0.length % 256, p0.length / 256, p1.length % 256, p1.length / 256, p2.length % 256, p2.length / 256] ++ p0 ++ p1) p3 (by simp) _ _ (by simp; omega) (by simp; omega)
        rw [q]; exact ⟨g2.2.2.1, g2.2.2.2 T r⟩
      | 3, _ =>
        have q : part (p0.length % 256 :: p0.length / 256 :: p1.length % 256 :: p1.length / 256 :: p2.length % 256 :: p2.length / 256 :: (p0 ++ (p1 ++ (p2 ++ p3)))) 3 = p3 := by
          unfold part; rw [ite_eq_right (by decide), f3]; exact pt 3 p3 ([p0.length % 256, p0.length / 256, p1.length % 256, p1.length / 256, p2.length % 256, p2.length / 256] ++ p0 ++ p1 ++ p2) [] (by simp) _ _ (by simp; omega) (by simp; omega)
        rw [q]; exact ⟨g3.2.2.1, g3.2.2.2 T r⟩
/-- No entry belongs to two symbols. -/
theorem first_inj {ws : List Nat} {n k t s : Nat} (hn : n < ws.length) (hk : k < ws.length) (zn : ws.getD n 0 ≠ 0) (zk : ws.getD k 0 ≠ 0)
    (ht : t < 2 ^ (ws.getD n 0 - 1)) (hs : s < 2 ^ (ws.getD k 0 - 1)) (e : first ws n + t = first ws k + s) : n = k := by
  have less {n k t s : Nat} (hn : n < ws.length) (zn : ws.getD n 0 ≠ 0) (ht : t < 2 ^ (ws.getD n 0 - 1)) (l : ws.getD n 0 < ws.getD k 0) : first ws n + t < first ws k + s := by
    have c := cnt_take_lt hn
    have a := acc_mono (R := cnt ws) (show ws.getD n 0 ≤ ws.getD k 0 - 1 by omega)
    obtain ⟨m, hm⟩ : ∃ m, ws.getD n 0 = m + 1 := ⟨ws.getD n 0 - 1, by omega⟩
    have c' := Nat.mul_le_mul_right (2 ^ m) (show cnt (ws.take n) (ws.getD n 0) + 1 ≤ cnt ws (ws.getD n 0) from c)
    rw [hm] at ht a c'
    simp only [Nat.add_sub_cancel, acc] at ht a
    unfold first
    rw [hm, Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.one_mul] at c'
    omega
  rcases Nat.lt_trichotomy (ws.getD n 0) (ws.getD k 0) with l | l | l
  · have := less (s := s) hn zn ht l; omega
  · unfold first at e
    rw [l] at e ht
    have p := Nat.two_pow_pos (ws.getD k 0 - 1)
    have e : cnt (ws.take n) (ws.getD k 0) * 2 ^ (ws.getD k 0 - 1) + t = cnt (ws.take k) (ws.getD k 0) * 2 ^ (ws.getD k 0 - 1) + s := by omega
    have d := congrArg (· / 2 ^ (ws.getD k 0 - 1)) e
    simp only [Nat.mul_comm _ (2 ^ (ws.getD k 0 - 1)), Nat.mul_add_div p, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hs, Nat.add_zero] at d
    exact cnt_inj hn hk l (by rw [l]; exact d)
  · have := less (s := t) hk zk hs l; omega
/-- There is a table for the lengths, so what `Streamed` says of every such table is not empty. -/
theorem reads_some {lens : List Nat} {L : Nat} : ∃ T, Reads T lens L := by
  classical
  let ws := lens.map (weight L)
  let Q (x n : Nat) : Prop := n < ws.length ∧ ws.getD n 0 ≠ 0 ∧ ∃ t, t < 2 ^ (ws.getD n 0 - 1) ∧ x = first ws n + t
  refine ⟨⟨L, fun x => if h : ∃ n, Q x n then L + 1 - ws.getD h.choose 0 + 256 * h.choose else 0⟩, rfl, fun n hn z t ht => ?_⟩
  have h : ∃ k, Q (first ws n + t) k := ⟨n, hn, z, t, ht, rfl⟩
  show (if h : ∃ k, Q (first ws n + t) k then L + 1 - ws.getD h.choose 0 + 256 * h.choose else 0) = _
  rw [dite_eq_left h]
  obtain ⟨a, b, s, hs, e⟩ := h.choose_spec
  rw [← first_inj hn a z b ht hs e]
end Zstd.Written
