import treego.treego_gen
import encgo.close
/-! The nodes of huff0's tree: what each of the functions that read and write a field does. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace treego
theorem log2_div {v b : Nat} (h : v / 2 ^ b ≠ 0) : Nat.log2 v = Nat.log2 (v / 2 ^ b) + b := by
  obtain ⟨x, y⟩ := (Nat.log2_eq_iff (n := v / 2 ^ b) (k := (v / 2 ^ b).log2) h).1 rfl
  have hv : v ≠ 0 := fun e => h (by rw [e, Nat.zero_div])
  refine (Nat.log2_eq_iff hv).2 ⟨?_, ?_⟩
  · rw [Nat.pow_add]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).1 x
  · rw [show (v / 2 ^ b).log2 + b + 1 = (v / 2 ^ b).log2 + 1 + b by omega, Nat.pow_add]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).1 y
/-- `math/bits.Len32` less one, when `x` has the highest byte of `v` that is not 0 and `n` is where it begins. -/
theorem log_at {v x : UInt32} {n : Int64} (b : Nat) (hn : n.toInt = b) (hb : b ≤ 24) (hx : x.toNat = v.toNat / 2 ^ b) (h1 : x.toNat < 256) (h0 : x.toNat ≠ 0) :
    isLog v (conv (n + conv (Go2Lean.Bits.len8tab.data[(conv (conv x : UInt8) : Int64).toInt.toNat]!) - 1)) := by
  have t := tab8 ⟨x.toNat, h1⟩ h0
  dsimp only at t
  have g := Nat.log2_lt (n := x.toNat) (k := 8) h0 |>.2 h1
  show UInt32.toNat _ = _
  rw [idx32 h1, Int.toNat_natCast, log2_div (hx ▸ h0), ← hx]
  generalize Go2Lean.Bits.len8tab.data[x.toNat]! = w at *
  have e : (n + conv w - 1).toInt = w.toNat + b - 1 := by
    have o : Int64.toInt 1 = 1 := rfl
    have a : (n + conv w).toInt = w.toNat + b := by rw [add_ok, conv8_i, hn] <;> (try rw [conv8_i]) <;> omega
    rw [sub_ok, a, o]; rw [a, o]; omega
  rw [convi_32 (by omega) (by omega), e]; omega
theorem shr_nat (v : UInt32) (n : Nat) (h : n < 32) : (v >>> UInt32.ofNat n).toNat = v.toNat / 2 ^ n := by
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
theorem log_0 {v : UInt32} (h0 : ¬ (v.toNat : Int) = 0) (h : ¬ 256 ≤ v) : isLog v (conv ((0 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv v : UInt8) : Int64).toInt.toNat]!) - 1)) := by
  rw [UInt32.le_iff_toNat_le, show (256 : UInt32).toNat = 256 from rfl] at h
  exact log_at 0 rfl (by decide) (by simp) (by omega) (by omega)
theorem log_8 {v : UInt32} (g : ¬ 65536 ≤ v) (h : 256 ≤ v) : isLog v (conv ((0 : Int64) + (8 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> 8) : UInt8) : Int64).toInt.toNat]!) - 1)) := by
  rw [UInt32.le_iff_toNat_le, show (256 : UInt32).toNat = 256 from rfl] at h; rw [UInt32.le_iff_toNat_le, show (65536 : UInt32).toNat = 65536 from rfl] at g
  have s := shr_nat v 8 (by decide)
  exact log_at 8 rfl (by decide) s (by rw [show (8 : UInt32) = UInt32.ofNat 8 from rfl, s]; omega) (by rw [show (8 : UInt32) = UInt32.ofNat 8 from rfl, s]; omega)
theorem log_16 {v : UInt32} (g : 65536 ≤ v) (h : ¬ 256 ≤ v >>> (16 : UInt32)) : isLog v (conv ((16 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> (16 : UInt32)) : UInt8) : Int64).toInt.toNat]!) - 1)) := by
  have s := shr_nat v 16 (by decide)
  rw [show UInt32.ofNat 16 = (16 : UInt32) from rfl] at s
  rw [UInt32.le_iff_toNat_le, show (256 : UInt32).toNat = 256 from rfl] at h; rw [UInt32.le_iff_toNat_le, show (65536 : UInt32).toNat = 65536 from rfl] at g
  exact log_at 16 rfl (by decide) s (by omega) (by omega)
theorem log_24 {v : UInt32} (h : 256 ≤ v >>> (16 : UInt32)) : isLog v (conv ((16 : Int64) + (8 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> (16 : UInt32) >>> (8 : UInt32)) : UInt8) : Int64).toInt.toNat]!) - 1)) := by
  have s := shr_nat v 16 (by decide); have s' := shr_nat (v >>> (16 : UInt32)) 8 (by decide); have := v.toNat_lt
  rw [show UInt32.ofNat 16 = (16 : UInt32) from rfl] at s; rw [show UInt32.ofNat 8 = (8 : UInt32) from rfl, s] at s'
  rw [UInt32.le_iff_toNat_le, show (256 : UInt32).toNat = 256 from rfl] at h
  exact log_at 24 rfl (by decide) (by rw [s', Nat.div_div_eq_div_mul]) (by omega) (by omega)
theorem nodeElt.count'.correct : nodeElt.count'.spec := by
  intro e
  vcgen [nodeElt.count']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Zstd.Written.get_count _ | trace_state
go_spec nodeElt.count'.correct
theorem nodeElt.parent'.correct : nodeElt.parent'.spec := by
  intro e
  vcgen [nodeElt.parent']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Zstd.Written.get_parent _ | trace_state
go_spec nodeElt.parent'.correct
theorem nodeElt.symbol'.correct : nodeElt.symbol'.spec := by
  intro e
  vcgen [nodeElt.symbol']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Zstd.Written.get_sym _ | trace_state
go_spec nodeElt.symbol'.correct
theorem nodeElt.nbBits'.correct : nodeElt.nbBits'.spec := by
  intro e
  vcgen [nodeElt.nbBits']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Zstd.Written.get_bits _ | trace_state
go_spec nodeElt.nbBits'.correct
theorem nodeElt.setCount'.correct : nodeElt.setCount'.spec := by
  intro e c
  vcgen [nodeElt.setCount']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Option.some_ne_none _ | exact Zstd.Written.set_count _ _ | trace_state
go_spec nodeElt.setCount'.correct
theorem conv_pos {p : Int16} (h : 0 ≤ p.toInt) : ((conv p : UInt16).toNat : Int) = p.toInt := by rw [conv16i_16 h]; omega
theorem nodeElt.setParent'.correct : nodeElt.setParent'.spec := by
  intro e p
  vcgen [nodeElt.setParent']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact Option.some_ne_none _
    | (have h := conv_pos t!; have a := Zstd.Written.set_parent ‹UInt64› (conv p : UInt16); exact ⟨a.1, by rw [a.2.1]; exact h, a.2.2⟩)
    | trace_state
go_spec nodeElt.setParent'.correct
theorem nodeElt.setNbBits'.correct : nodeElt.setNbBits'.spec := by
  intro e n
  vcgen [nodeElt.setNbBits']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Option.some_ne_none _ | exact Zstd.Written.set_bits _ _ | trace_state
go_spec nodeElt.setNbBits'.correct
theorem makeNodeElt.correct : makeNodeElt.spec := by
  intro c s
  vcgen [makeNodeElt]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Zstd.Written.made_node _ _ | trace_state
go_spec makeNodeElt.correct
theorem counts.correct : counts.spec := by
  intro a n
  vcgen [counts]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | c_num
    | (intro k hk; have := (show ∀ k : Nat, k < _ → _ = _ by assumption) k hk; rw [this]; congr 1; exact Nat.zero_add k)
    | trace_state
go_spec counts.correct
theorem room.correct : room.spec := by
  intro n
  vcgen [room]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | c_num | trace_state
go_spec room.correct
theorem peeks_low {a : Slice UInt64} {b : UInt64} {i : Int16} {r : UInt32} (h : i < 0) (c : isCount b r) : peeks a b i r := by
  unfold peeks; rw [ite_eq_left (by rw [Int16.lt_iff_toInt_lt] at h; exact h)]; exact c
theorem peeks_at {a : Slice UInt64} {b : UInt64} {i : Int16} {r : UInt32} (h : ¬ i < 0) (c : isCount (a.data[(conv i : Int64).toInt.toNat]!) r) : peeks a b i r := by
  unfold peeks; rw [ite_eq_right (by rw [Int16.lt_iff_toInt_lt] at h; exact h)]; rw [conv16i_i] at c; exact c
theorem «at».correct : «at».spec := by
  intro a b i
  vcgen [«at»]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | exact Option.some_ne_none _ | exact peeks_low t! t! | exact peeks_at t! t! | c_num | trace_state
go_spec «at».correct
theorem highBit32.correct : highBit32.spec := by
  intro v
  vcgen [highBit32, Go2Lean.Bits.Len32]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible exact log_0 t! t!
    | with_reducible exact log_8 t! t!
    | with_reducible exact log_16 t! t!
    | with_reducible exact log_24 t!
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; rw [Go2Lean.Bits.len8tab.size_eq]; decide)
    | trace_state
go_spec highBit32.correct
end treego
