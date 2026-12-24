import Zstd.Call
import Zstd.Dec.Source
import Zstd.Dec.Reads
/-! What `Source.lean` assumes, as the proofs about both decoders need it. -/
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open VG (Mem Addr Region)
variable {g : Src} {mem : Mem} {z : Fills} {W : World}

theorem stream_eq : g.stream mem = le (flat mem) g.inp.toNat g.len := by
  have := at_read mem g.inp 0 g.len
  simpa only [Src.stream, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] using this
/-- Where the machine of the proofs has the tables. -/
def At (g : Src) (W : World) : Prop := ∀ p, W.base (kt p) = (g.dt p).toNat
theorem tab_eq (A : At g W) : tab W (fun _ => flat mem) = g.table mem :=
  funext fun p => funext fun i => by simp only [tab, tabw, Src.table, num_eq, A p]
/-- The words that the first sequence starts from. -/
def Src.w (g : Src) (mem : Mem) (p : Part) : Nat := num mem g.ctx (72 + 8 * p.n)
theorem Src.Good.ks (h : g.Good z mem) (A : At g W) : ∃ lim, Ks W (fun _ => flat mem) z g.size lim ∧ ∀ p, Okw g.size lim z p (g.w mem p) := by
  have few : ∃ lim : Part → Nat, z = .one → (∀ p c, g.has mem p c → c.extra + c.bits ≤ lim p) ∧ lim .ll + lim .ml + lim .off ≤ 56 := by
    cases z with
    | two => exact ⟨fun _ => 0, fun q => by cases q⟩
    | one => obtain ⟨l, h⟩ := h.few rfl; exact ⟨l, fun _ => h⟩
  obtain ⟨lim, few⟩ := few
  have good : ∀ p w, w < W64 → g.has mem p (cell p w) → Okw g.size lim z p w := fun p w l q => ⟨l, h.cells p _ q, fun e => (few e).1 p _ q⟩
  exact ⟨lim, ⟨h.size, fun p i hi => good p _ (le_lt8 ..) (.inr ⟨i, hi, congrFun (congrFun (tab_eq A) p) i⟩), fun e => (few e).2⟩, fun p => good p _ (num_lt ..) (.inl rfl)⟩
theorem Src.Good.prev_ok (h : g.Good z mem) (n : Nat) : Prev.Ok (g.start mem n).r := ⟨⟨(h.prev 144 (by simp)).1, num_lt ..⟩, ⟨(h.prev 152 (by simp)).1, num_lt ..⟩, (h.prev 160 (by simp)).1, num_lt ..⟩
theorem Src.Good.val (h : g.Good z mem) : le (flat mem) (g.br.toNat + 24) 8 = word (le (flat mem) g.inp.toNat g.len) (g.cursor mem) :=
  (num_eq ..).symm.trans (h.reader.1.trans (by rw [stream_eq]; rfl))
theorem decoded_eq {n : Nat} : g.decoded mem n = if g.bitsRead mem ≤ 64 then
    all (g.table mem) (g.stream mem) g.cnt (at' (g.w mem) (g.start mem n).r n (8 * g.cursor mem + 64 - g.bitsRead mem)) else none := by
  unfold Src.decoded
  by_cases q : 64 < g.bitsRead mem
  · rw [ite_eq_left q, ite_eq_right (by omega)]
  · rw [ite_eq_right q, ite_eq_left (by omega)]; rfl
/-- The arguments. -/
theorem args_ok {P : Addr} {arg : Nat → Nat} (h : mem.readW P 64 = g.s ∧ mem.readW (P + 8) 64 = g.br ∧ mem.readW (P + 16) 64 = g.ctx) (l : P.toNat + 24 < 281474976710656)
    (a0 : arg 0 = g.s.toNat) (a1 : arg 1 = g.br.toNat) (a2 : arg 2 = g.ctx.toNat) : ∀ i, i < 3 → (mem.read (BitVec.ofNat 64 (P.toNat + 8 * i)) 8).toNat = arg i := by
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · rw [show BitVec.ofNat 64 (P.toNat + 8 * 0) = P by bv_omega, flat_read, a0]; exact read_of h.1
  · rw [show BitVec.ofNat 64 (P.toNat + 8 * 1) = P + 8 by bv_omega, flat_read, a1]; exact read_of h.2.1
  · rw [show BitVec.ofNat 64 (P.toNat + 8 * 2) = P + 16 by bv_omega, flat_read, a2]; exact read_of h.2.2
theorem Src.Good.tab0 (h : g.Good z mem) : le (flat mem) g.ctx.toNat 8 = (g.dt .ll).toNat := by simpa only [Part.n, Nat.mul_zero, Nat.add_zero] using read_at (h.tabs .ll)

/-! What a run leaves of the reader and the repeated offsets. -/
variable {F : Lay} {P : Nat} {rd wr : List Region} {mem' : Mem} {u : St} {rt : Nat} {sl : Nat → Nat}
theorem Src.reader_of (r : MRel W F P mem mem' u.mem rt sl) (X : Fixed W F P rd wr) (e : g.br.toNat = W.base .k1) (l : W.len .k1 = 41) :
    g.cursor mem' = le (u.mem .k1) (W.base .k1 + 32) 8 ∧ g.bitsRead mem' = le (u.mem .k1) (W.base .k1 + 40) 1 :=
  ⟨r.num X .k1 e (by omega), by rw [← r.at X .k1 e (d := 40) (w := 1) (by omega) (by decide), at_read, ← at8]; rfl⟩
theorem Src.left_of (r : MRel W F P mem mem' u.mem rt sl) (X : Fixed W F P rd wr) (e0 : g.s.toNat = W.base .k0) (l0 : W.len .k0 = 264) (e1 : g.br.toNat = W.base .k1) (l1 : W.len .k1 = 41)
    {c b : Nat} {x : State} (B : Back W (g.stream mem) c b x.r u) (b64 : b ≤ 64 ∧ (b < 64 ∨ c = 0)) (xp : x.p = 8 * c + 64 - b) : g.Left mem mem' x := by
  obtain ⟨cu, bi⟩ := Src.reader_of r X e1 l1
  replace cu := cu.trans B.cur; replace bi := bi.trans B.bits
  exact ⟨⟨by rw [cu, bi]; exact b64, by rw [cu, bi]; exact xp.symm⟩, by rw [cu]; exact (r.num X .k1 e1 (d := 24) (by omega)).trans B.val,
    (r.num X .k0 e0 (by omega)).trans B.p1, (r.num X .k0 e0 (by omega)).trans B.p2, (r.num X .k0 e0 (by omega)).trans B.p3⟩
end Zstd.Dec
