import BabaiDiameter.Models.Parameters

/-! The length and accuracy conditions for the common witnesses, at the
paper's original radii. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real

structure WitnessBounds (X Q : ℝ) (s j : ℕ) : Prop where
  xp : 0 < X
  qp : 100 ≤ Q
  depth : 0 < s
  card : ⌈2*X⌉₊ ≤ 2^s
  gap : 2 * (⌈2*X⌉₊ : ℝ) * (1 / Q^2) ≤ 1/Q
  shrink : shrinkBound (1 / Q^4) s ≤ 1/Q^3
  merge : mergeError (1 / Q^4) (1/Q^3) s ≤ 1/Q^2
  fit : let H : ℝ := ⌈2*X⌉₊
        let R : ℝ := ⌈4*X⌉₊
        mergeRadius H (mergeRadius H (mergeRadius H R s) s) j ≤ Q^2

namespace Regime
variable {k X : ℝ} (h : Regime k X)
include h

theorem witness_shrink :
    shrinkBound (1 / radiusScale k X^4) (witnessDepth X) ≤ 1 / radiusScale k X^3 := by
  let Q := radiusScale k X
  have qp : 0 < Q := exp_pos _
  have qh : 100 ≤ Q := by unfold Q; linarith [h.scale_large]
  have step : exp (-((2:ℝ)^witnessDepth X)) ≤ 1 / Q^4 := by
    unfold Q
    rw [one_div, radiusScale, ← Real.exp_nat_mul, ← exp_neg, exp_le_exp, neg_le_neg_iff, Nat.cast_ofNat]
    exact h.depth_scale
  change exp (-((2:ℝ)^witnessDepth X)) / 4 + 48 * (1 / Q^4) ≤ 1/Q^3
  calc
    _ ≤ (1/Q^4)/4 + 48*(1/Q^4) := by linarith only [step]
    _ ≤ _ := by field_simp; linarith

theorem witness_merge :
    mergeError (1 / radiusScale k X^4) (1 / radiusScale k X^3) (witnessDepth X) ≤
      1 / radiusScale k X^2 := by
  let Q := radiusScale k X
  have qp : 0 < Q := exp_pos _
  have qh : 8 ≤ Q := by unfold Q; linarith [h.scale_large]
  have big : 2 * (4:ℝ)^witnessDepth X ≤ Q := by
    have le := mul_le_mul (by linarith [h.large] : 2 ≤ X) h.depth_upper (by positivity) h.positive.le
    rw [← pow_succ'] at le
    exact le.trans (h.dominates_fixed (by norm_num))
  have add : 1/Q^3 + 8 * (1/Q^4) ≤ 2/Q^3 := by field_simp; linarith
  calc
    _ ≤ (4:ℝ)^witnessDepth X * (1/Q^3 + 8 * (1/Q^4)) :=
      sub_le_self _ (by positivity : 0 ≤ 8 * (1/Q^4))
    _ ≤ (4:ℝ)^witnessDepth X * (2/Q^3) := mul_le_mul_of_nonneg_left add (by positivity)
    _ ≤ 1/Q^2 := by field_simp; linarith

theorem witness_fit :
    let H : ℝ := ⌈2*X⌉₊
    let R : ℝ := ⌈4*X⌉₊
    let s := witnessDepth X
    mergeRadius H (mergeRadius H (mergeRadius H R s) s) (commutatorDepth k X) ≤
      radiusScale k X^2 := by
  intro H R s
  have xp := h.positive
  have hh : H ≤ 2*X+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X)).le
  have hr : R ≤ 4*X+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*X)).le
  have hp : 0 ≤ H := Nat.cast_nonneg _
  have rp : 0 ≤ R := Nat.cast_nonneg _
  have first : R + 2*H ≤ X^2 := by nlinarith [h.large]
  have base : 4^s * (4^s * (R + 2*H)) ≤ radiusScale k X := by
    calc
      _ ≤ X^13 * (X^13 * X^2) := by
        have le : (4:ℝ)^s ≤ X^13 := h.depth_upper
        gcongr
      _ = X^28 := by ring
      _ ≤ _ := h.dominates_fixed (by norm_num)
  unfold mergeRadius
  rw [sub_add_cancel, sub_add_cancel, sq (radiusScale k X)]
  exact (sub_le_self _ (by positivity : 0 ≤ 2*H)).trans
    (mul_le_mul h.commutator_upper base (by positivity) (exp_pos _).le)

theorem witness_bounds : WitnessBounds X (radiusScale k X) (witnessDepth X) (commutatorDepth k X) := by
  refine ⟨h.positive, by linarith [h.scale_large], by unfold witnessDepth; omega,
    h.depth_card, ?_, h.witness_shrink, h.witness_merge, h.witness_fit⟩
  have xp := h.positive
  have qp : 0 < radiusScale k X := exp_pos _
  have le := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X)).le
  have q := h.dominates_fixed (show 2 ≤ 10^20 by norm_num)
  field_simp
  nlinarith [h.large]

end Regime
end BabaiDiameter
