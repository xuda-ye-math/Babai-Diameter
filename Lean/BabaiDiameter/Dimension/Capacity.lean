import BabaiDiameter.Models.Separation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A volume bound for separated local images in the operator norm unit ball.
The ambient space of complex matrices has real dimension twice the number of entries. -/
set_option autoImplicit false
namespace BabaiDiameter
open MeasureTheory Metric Module Real
open scoped ENNReal

theorem bounded_packing {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : Finset I) (u : I → E)
    {a : ℝ} (ap : 0 < a) {m : ℕ} (fit : 1+a ≤ 2^m*a)
    (small : ∀ x ∈ D, ‖u x‖ ≤ 1)
    (apart : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → a+a ≤ ‖u x - u y‖) :
    D.card ≤ 2^(m * finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have dis : Set.PairwiseDisjoint (D : Set I) (fun i => ball (u i) a) := by
    intro i hi j hj h
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact apart i hi j hj h
  have cover : (⋃ i ∈ D, ball (u i) a) ⊆ ball (0:E) (2^m*a) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right,add_comm]
    exact le_trans (add_le_add_left (small i hi) a) fit
  have vol := measure_mono (μ:=μ) cover
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos 0 (by positivity : (0:ℝ) < 2^m)] at vol
  simp only [μ.addHaar_ball_center,Finset.sum_const,nsmul_eq_mul] at vol
  have b := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ ap).ne'
    measure_ball_lt_top.ne).mp vol
  have c := ENNReal.toReal_le_of_le_ofReal (by positivity) b
  rw [pow_mul]
  exact_mod_cast c

end BabaiDiameter
