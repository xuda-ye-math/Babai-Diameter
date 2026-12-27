import BabaiDiameter.Width.Lifts

/-! Deep lifts of a perfect group, with polynomial cost independent of commutator width. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P : Type*} [Group G] [Group H] [Group P] {μ ν : Law G} {s r t X Y : ℝ}

theorem duration [Fintype G] (size : log (Nat.card G) ≤ X) :
    (1/8:ℝ)^(⌈2*X⌉₊ + 1) < 1 / (Fintype.card G:ℝ) := by
  rw [Nat.card_eq_fintype_card] at size
  rw [one_div,inv_pow,one_div,inv_lt_inv₀ (by positivity) (by positivity),
    ← log_lt_log_iff (by positivity) (by positivity),log_pow,Nat.cast_succ]
  have k : 1/2 ≤ log 8 := Vtlean.NonVN.half_le_log_two.trans
    (log_le_log (by norm_num) (by norm_num))
  linarith only [size,Nat.le_ceil (2*X),
    mul_le_mul_of_nonneg_left k (show 0 ≤ (⌈2*X⌉₊:ℝ)+1 by positivity)]

variable [Finite G] [Group.IsPerfect G] {V : BallSystem H} {p : H →* P} {e : G →* P}
  {D : Subgroup H}

theorem perfect (sn : 0 ≤ s) (size : log (Nat.card G) ≤ X)
    (a : ∀ x, ∃ y ∈ V.sets s, y ∈ D ∧ p y = e x) (l : ℕ) :
    ∀ x, ∃ y ∈ V.sets (((⌈2*X⌉₊:ℝ)+1)*(16^l*s)), y ∈ Layers.term D l ∧ p y = e x := by
  let : Fintype G := Fintype.ofFinite _
  have step (j : ℕ) : ∃ μ : Law G, Mix μ (1/8) ∧ Through V p e (Layers.term D j) (16^j*s) μ := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul,Layers.zero]
      exact ⟨unif G,mix_uniform (by norm_num),fun x _ => a x⟩
    | succ j ih =>
      obtain ⟨μ,h,lift⟩ := ih
      rw [pow_succ',mul_assoc,Layers.succ]
      exact ⟨_,h.refresh,lift.next (by positivity)⟩
  obtain ⟨μ,h,lift⟩ := step l
  have full := (h.run _).full (duration size)
  have short := lift.run (by positivity) (⌈2*X⌉₊+1)
  rw [Nat.cast_add,Nat.cast_one] at short
  exact fun x => short x (full x)

end BabaiDiameter.Width
