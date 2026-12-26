import Zstd.Link
import Zstd.Spec.Call
/-! From what a contract says about the places in memory to the regions of the proof's machine. -/
namespace Zstd.Asm
open VG (Mem Addr Region InRegions)

/-- The regions `reg`, of which those in `wk` may be written. -/
@[reducible] def World.of (reg : K → Region) (wk : List K) (arg : Nat → Nat) : World where
  base k := (reg k).base.toNat
  len k := (reg k).len
  wr k := wk.contains k
  arg := arg
/-- The slots of `L`, for `stack`. -/
def frame (L : Lay) : Nat × Nat := (L.sp - L.low, L.slots)

theorem pairwise_ne {α : Type} {R : α → α → Prop} (sy : ∀ {a b}, R a b → R b a) : ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, h, _, _, _ => by cases h
  | x :: l, p, a, ha, b, hb, n => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp ha with e | h1 <;> rcases List.mem_cons.mp hb with e' | h2
    · exact absurd (e.trans e'.symm) n
    · rw [e]; exact p1 b h2
    · rw [e']; exact sy (p1 a h1)
    · exact pairwise_ne sy p2 a h1 b h2 n

theorem fixed_of {L : Lay} {reg : K → Region} {wk rk : List K} {arg : Nat → Nat} {rd wr : List Region} {P : Addr} (X : Places rd wr)
    (hr : rd = ⟨P, 8 * L.args⟩ :: rk.map reg)
    (hw : wr = wk.map reg ++ (stack (frame L) P ++ if L.res = 0 then [] else [⟨P + BitVec.ofNat 64 (8 * L.args), L.res⟩]))
    (all : ∀ k, k ∈ wk ∨ k ∈ rk ∨ reg k = ⟨0, 0⟩) (ne : ∀ k ∈ wk, k ∉ rk)
    (few : L.args ≤ 16 ∧ L.res ≤ 8 ∧ L.slots ≤ 12 ∧ L.low + 8 * L.slots + 8 ≤ L.sp ∧ L.sp ≤ 4096 ∧ L.sp % 8 = 0)
    (sp : L.sp ≤ P.toNat) : Fixed (World.of reg wk arg) L P.toNat rd wr := by
  obtain ⟨lo, p1, p2⟩ := X
  have mw : ∀ {k}, k ∈ wk → reg k ∈ wr := fun h => by rw [hw]; exact List.mem_append_left _ (List.mem_map_of_mem h)
  have mr : ∀ {k}, k ∈ rk → reg k ∈ rd := fun h => by rw [hr]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
  have ma : (⟨P, 8 * L.args⟩ : Region) ∈ rd := by rw [hr]; exact List.mem_cons_self ..
  have la := lo _ (List.mem_append_left _ ma)
  have wc : ∀ {k}, wk.contains k = true → k ∈ wk := fun h => List.contains_iff_mem.mp h
  have zero : ∀ {a n b : Nat}, Apart a n b 0 := ⟨.inr (.inl rfl)⟩
  -- Every region is apart from anything else that may be written, other than itself.
  have ap : ∀ {r : Region}, r ∈ stack (frame L) P ++ (if L.res = 0 then [] else [⟨P + BitVec.ofNat 64 (8 * L.args), L.res⟩]) →
      ∀ k, Apart (reg k).base.toNat (reg k).len r.base.toNat r.len := by
    intro r h k
    rcases all k with q | q | q
    · rw [hw] at p1; exact disj ((List.pairwise_append.mp p1).2.2 _ (List.mem_map_of_mem q) _ h)
    · exact disj' (disj (p2 r (by rw [hw]; exact List.mem_append_right _ h) _ (mr q)))
    · rw [q]; exact ⟨.inl rfl⟩
  have mres : 0 < L.res → (⟨P + BitVec.ofNat 64 (8 * L.args), L.res⟩ : Region) ∈
      stack (frame L) P ++ (if L.res = 0 then [] else [⟨P + BitVec.ofNat 64 (8 * L.args), L.res⟩]) := by
    intro q; exact List.mem_append_right _ (by rw [ite_eq_right (by omega)]; exact List.mem_singleton.mpr rfl)
  have tr : (P + BitVec.ofNat 64 (8 * L.args)).toNat = P.toNat + 8 * L.args := by simp only at la; bv_omega
  have top : P.toNat + 8 * L.args + L.res < 281474976710656 := by
    rcases (by omega : L.res = 0 ∨ 0 < L.res) with q | q
    · simp only at la; omega
    · have := lo _ (List.mem_append_right _ (by rw [hw]; exact List.mem_append_right _ (mres q))); simp only [tr] at this; omega
  have hf : 0 < L.slots → (⟨BitVec.ofNat 64 (P.toNat - L.sp + L.low), 8 * L.slots⟩ : Region) ∈ stack (frame L) P ∧
      (BitVec.ofNat 64 (P.toNat - L.sp + L.low)).toNat = P.toNat - L.sp + L.low := by
    intro q
    refine ⟨?_, by simp only at la; rw [BitVec.toNat_ofNat]; omega⟩
    rw [stack, frame, ite_eq_right (by dsimp only; omega)]
    rw [show BitVec.ofNat 64 (P.toNat - L.sp + L.low) = P - BitVec.ofNat 64 (L.sp - L.low) by simp only at la; bv_omega]; exact List.mem_singleton.mpr rfl
  refine ⟨few, sp, top, fun k => ?_, fun k hk => ?_, ?_, fun q => ?_, fun k j n w => ?_, fun k => ?_, fun k w => ?_, fun q => ?_, fun k => ?_⟩
  · rcases all k with q | q | q
    · exact lo _ (List.mem_append_right _ (mw q))
    · exact lo _ (List.mem_append_left _ (mr q))
    · show (reg k).base.toNat + (reg k).len < _; rw [q]; decide
  · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rcases all k with q | q | q
    · rw [ite_eq_left (List.contains_iff_mem.mpr q)]; exact mw q
    · rw [ite_eq_right (fun e => ne k (wc e) q)]; exact mr q
    · exact absurd hk (by show ¬ 0 < (reg k).len; rw [q]; exact Nat.lt_irrefl 0)
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact ma
  · rw [show BitVec.ofNat 64 (P.toNat + 8 * L.args) = P + BitVec.ofNat 64 (8 * L.args) by simp only at la; bv_omega, hw]; exact List.mem_append_right _ (mres q)
  · rcases all j with q | q | q
    · rw [hw] at p1
      exact disj (pairwise_ne (R := fun k j => (reg k).Disjoint (reg j)) (fun h a h1 h2 => h a h2 h1) (List.pairwise_map.mp (List.pairwise_append.mp p1).1) k (wc w) j q n)
    · exact disj (p2 _ (mw (wc w)) _ (mr q))
    · show Apart _ _ _ (reg j).len; rw [q]; exact zero
  · rcases (by omega : L.res = 0 ∨ 0 < L.res) with q | q
    · rw [q]; exact zero
    · have := ap (mres q) k; rw [tr] at this; exact this
  · exact disj (p2 _ (mw (wc w)) _ ma)
  · obtain ⟨q, _⟩ := hf q; rw [hw]; exact List.mem_append_right _ (List.mem_append_left _ q)
  · by_cases q : 0 < L.slots
    · obtain ⟨q, e⟩ := hf q
      have := ap (List.mem_append_left _ q) k; rw [e] at this; exact this
    · rw [show L.slots = 0 by omega]; exact zero

/-! What a contract says about the memory, `d` bytes from an address in it, as what the proof's machine finds there. -/
theorem at_read (mem : Mem) (a : Addr) (d w : Nat) : (mem.read (a + BitVec.ofNat 64 d) w).toNat = le (flat mem) (a.toNat + d) w :=
  read_le _ _ _ _ _ fun j _ => by simp only [flat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem at64 (mem : Mem) (a : Addr) (d : Nat) : (mem.readW (a + BitVec.ofNat 64 d) 64).toNat = le (flat mem) (a.toNat + d) 8 := by
  rw [← at_read]; simp only [Mem.readW, BitVec.setWidth_eq]
theorem at32 (mem : Mem) (a : Addr) (d : Nat) : (mem.readW (a + BitVec.ofNat 64 d) 32).toNat = le (flat mem) (a.toNat + d) 4 := by
  rw [← at_read]; simp only [Mem.readW, BitVec.setWidth_eq]
theorem at16 (mem : Mem) (a : Addr) (d : Nat) : (mem.readW (a + BitVec.ofNat 64 d) 16).toNat = le (flat mem) (a.toNat + d) 2 := by
  rw [← at_read]; simp only [Mem.readW, BitVec.setWidth_eq]
theorem at8 (mem : Mem) (a : Addr) (d : Nat) : (mem (a + BitVec.ofNat 64 d)).toNat = le (flat mem) (a.toNat + d) 1 := by
  rw [le_one]; simp only [flat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem flat_at (mem : Mem) (a : Addr) : flat mem a.toNat = mem a := by simp only [flat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem num_eq (mem : Mem) (a : Addr) (d : Nat) : num mem a d = le (flat mem) (a.toNat + d) 8 := at64 ..
theorem num_lt (mem : Mem) (a : Addr) (d : Nat) : num mem a d < W64 := (mem.readW (a + BitVec.ofNat 64 d) 64).isLt
theorem read_of {mem : Mem} {a : Addr} {b : BitVec 64} (e : mem.readW a 64 = b) : le (flat mem) a.toNat 8 = b.toNat := by rw [← flat64, e]
theorem read_at {mem : Mem} {a : Addr} {d : Nat} {b : BitVec 64} (e : mem.readW (a + BitVec.ofNat 64 d) 64 = b) : le (flat mem) (a.toNat + d) 8 = b.toNat := by rw [← at64, e]
/-- The argument of a function that has one. -/
theorem arg_ok {mem : Mem} {P : Addr} {b : BitVec 64} (e : mem.readW P 64 = b) : ∀ i, i < 1 → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = b.toNat := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  rw [show BitVec.ofNat 64 (P.toNat + 8 * 0) = P by simp only [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq], flat_read]; exact read_of e
/-- And after a run. -/
theorem MRel.at {W : World} {L : Lay} {P : Nat} {rd wr : List Region} {mem0 mem : Mem} {m : K → Nat → Byte} {rt : Nat} {sl : Nat → Nat}
    (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) (k : K) {a : Addr} (e : a.toNat = W.base k) {d w : Nat} (o : d + w ≤ W.len k) (hw : 0 < w) :
    (mem.read (a + BitVec.ofNat 64 d) w).toNat = le (m k) (W.base k + d) w := by
  have := X.hi k
  exact (h.ld X (n := W.base k + d) (by bv_omega) ⟨by omega, by omega⟩ hw).2
theorem MRel.num {W : World} {L : Lay} {P : Nat} {rd wr : List Region} {mem0 mem : Mem} {m : K → Nat → Byte} {rt : Nat} {sl : Nat → Nat}
    (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) (k : K) {a : Addr} (e : a.toNat = W.base k) {d : Nat} (o : d + 8 ≤ W.len k) :
    num mem a d = le (m k) (W.base k + d) 8 := by
  simp only [Zstd.num, Mem.readW, BitVec.setWidth_eq]; exact h.at X k e o (by decide)
theorem MRel.byte {W : World} {L : Lay} {P : Nat} {rd wr : List Region} {mem0 mem : Mem} {m : K → Nat → Byte} {rt : Nat} {sl : Nat → Nat}
    (h : MRel W L P mem0 mem m rt sl) (X : Fixed W L P rd wr) (k : K) {a : Addr} (e : a.toNat = W.base k) {d : Nat} (o : d < W.len k) :
    mem (a + BitVec.ofNat 64 d) = m k (W.base k + d) := by
  have := X.hi k
  have q : (a + BitVec.ofNat 64 d).toNat = W.base k + d := by bv_omega
  rw [← h.bytes k _ (by omega) (by omega), q]
/-- A result of 8 bytes. -/
theorem MRel.res {W : World} {L : Lay} {P : Addr} {mem0 mem : Mem} {m : K → Nat → Byte} {rt : Nat} {sl : Nat → Nat}
    (h : MRel W L P.toNat mem0 mem m rt sl) {d : Nat} (e : 8 * L.args = d ∧ L.res = 8) : Zstd.num mem P d = rt := by
  have := h.rt
  rw [e.1, e.2, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  simp only [Zstd.num, Mem.readW, BitVec.setWidth_eq]; exact this
/-- A byte is as it was if it is in no region that changed there, nor in the result or a slot. -/
theorem MRel.kept {W : World} {L : Lay} {P : Nat} {mem0 mem : Mem} {m : K → Nat → Byte} {rt : Nat} {sl : Nat → Nat} (h : MRel W L P mem0 mem m rt sl) {a : Addr}
    (all : ∀ k, W.wr k = true → W.base k ≤ a.toNat → a.toNat < W.base k + W.len k → m k a.toNat = flat mem0 a.toNat)
    (r : ¬ (P + 8 * L.args ≤ a.toNat ∧ a.toNat < P + 8 * L.args + L.res)) (f : ¬ (P - L.sp + L.low ≤ a.toNat ∧ a.toNat < P - L.sp + L.low + 8 * L.slots)) : mem a = mem0 a := by
  by_cases c : ∃ k, W.wr k = true ∧ W.base k ≤ a.toNat ∧ a.toNat < W.base k + W.len k
  · obtain ⟨k, w, l, u⟩ := c; rw [← h.bytes k a l u, all k w l u, flat_at]
  · exact h.same a (fun k w q => c ⟨k, w, q⟩) r f
/-- A byte in none of `l`. -/
theorem out_of {l : List Region} {a : Addr} (h : ¬ InRegions l a 1) {b : Addr} {n : Nat} (m : ⟨b, n⟩ ∈ l) (hi : b.toNat + n < 281474976710656) :
    ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) := fun _ => h ⟨_, m, by simp only [Region.Contains]; bv_omega⟩
theorem out_at {l : List Region} {a : Addr} (h : ¬ InRegions l a 1) {b : Addr} {d n : Nat} (m : ⟨b + BitVec.ofNat 64 d, n⟩ ∈ l) (hi : b.toNat + d + n < 281474976710656) :
    ¬ (b.toNat + d ≤ a.toNat ∧ a.toNat < b.toNat + d + n) := by
  have e : (b + BitVec.ofNat 64 d).toNat = b.toNat + d := by bv_omega
  have := out_of h m (by rw [e]; exact hi)
  rwa [e] at this
/-- A byte that is in none of `l`, which has the slots, is not in one. -/
theorem not_frame {W : World} {L : Lay} {P : Addr} {rd wr : List Region} (X : Fixed W L P.toNat rd wr) {l : List Region} {a : Addr} (h : ¬ InRegions l a 1)
    (sub : ∀ r ∈ stack (frame L) P, r ∈ l) : ¬ (P.toNat - L.sp + L.low ≤ a.toNat ∧ a.toNat < P.toNat - L.sp + L.low + 8 * L.slots) := by
  have := X.lay; have := X.low; have := X.top
  by_cases z : L.slots = 0
  · omega
  · have e : (P - BitVec.ofNat 64 (L.sp - L.low)).toNat = P.toNat - L.sp + L.low := by bv_omega
    have := out_of h (sub ⟨P - BitVec.ofNat 64 (L.sp - L.low), 8 * L.slots⟩ (by rw [stack, frame, ite_eq_right z]; exact List.mem_singleton.mpr rfl)) (by rw [e]; omega)
    rwa [e] at this
end Zstd.Asm
