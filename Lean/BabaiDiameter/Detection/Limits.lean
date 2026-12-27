import BabaiDiameter.Columns.Permutation

/-! The two local targets fit the same logarithmic size bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G} [DecidableEq J]

omit [DecidableEq J] in
theorem permutations [Fintype J] [Nonempty J] (one : 1 ≤ Y) (small : (Fintype.card J:ℝ) ≤ Y) :
    log (Nat.card (Equiv.Perm J)) ≤ Y^10 := by
  have jp : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Nat.card_perm,Nat.card_eq_fintype_card]
  apply (log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_le.mpr (Nat.factorial_le_pow _))).trans
  rw [Nat.cast_pow,Real.log_pow]
  apply le_trans _ (pow_le_pow_right₀ one (by decide : 2 ≤ 10))
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos jp).trans
    (show (Fintype.card J:ℝ)-1 ≤ Y by linarith)) jp.le).trans (mul_le_mul_of_nonneg_right small (zero_le_one.trans one))

variable [Fintype J] (h : Columns.Setting V s Y D M e π χ)
include h

theorem card : Fintype.card J ≤ Fintype.card I := Fintype.card_le_of_surjective e h.onto

theorem perm_size : log (Nat.card (Equiv.Perm J)) ≤ Y^10 := by
  have : Nonempty J := h.model.dimension.map e
  exact permutations h.chart.one ((Nat.cast_le.mpr (card h)).trans h.chart.size)

theorem column_size (w : Columns.Common V s Y D χ T R) :
    log (Nat.card (Columns.Target χ T)) ≤ Y^10 := by
  apply (h.target_size w.small).trans
  apply le_trans _ (pow_le_pow_right₀ h.chart.one (by decide : 2 ≤ 10))
  rw [pow_two]
  exact mul_le_mul (by linarith only [h.chart.large]) h.chart.size (Nat.cast_nonneg _) h.chart.Ypos.le

end BabaiDiameter.Detection
