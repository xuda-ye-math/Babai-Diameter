import BabaiDiameter.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

/-! Large counterexamples with one free parameter and no maximum over group structures. -/

namespace BabaiDiameter
open Real
universe u

/-- A choice of the paper's parameter u with uniform slack k on both sides. -/
def ScaleWitness (k X D : ℝ) : Prop :=
  k < log X ∧ ∃ u : ℝ, u = k * log X ∧
    0 < u ∧ u ≤ (log X)^3 ∧ k * (u * log X) < log D

/-- Convert a sufficiently large violation to the scale conditions.
The elementary bound D < N deals with the tiny orders too. -/
theorem scales_of_large_diameter {k : ℝ} (hk : 1 ≤ k) {N D : ℕ} (hd : D < N)
    (bad : exp ((4 * exp k + k^2) * log (scale N : ℝ)^2) < (D : ℝ)) :
    ScaleWitness k (scale N) D := by
  have hk0 : 0 < k := by linarith
  have hD : 1 < (D : ℝ) := lt_of_le_of_lt (one_le_exp (by positivity)) bad
  have hn : 3 ≤ N := by
    have : 1 < D := by exact_mod_cast hD
    omega
  have hn' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hx : 1 < scale N := by
    apply Nat.lt_ceil.mpr
    rw [Nat.cast_one]
    exact (lt_log_iff_exp_lt (by linarith)).mpr (exp_one_lt_three.trans_le hn')
  have hx' : (2 : ℝ) ≤ (scale N : ℝ) := by exact_mod_cast (show 2 ≤ scale N from hx)
  have hl : 1/2 ≤ log (scale N) :=
    Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) hx')
  have hs : (1:ℝ)/4 ≤ log (scale N)^2 := by nlinarith
  have hlog := (lt_log_iff_exp_lt (by linarith : 0 < (D : ℝ))).mpr bad
  have hupper : log (D : ℝ) ≤ (scale N : ℝ) :=
    (log_le_log (by linarith) (Nat.cast_le.mpr hd.le)).trans (Nat.le_ceil _)
  have hlarge : k < log (scale N) := by
    apply (lt_log_iff_exp_lt (by linarith)).mpr
    have first := mul_le_mul_of_nonneg_left hs (exp_pos k).le
    have extra := mul_nonneg (sq_nonneg k) (sq_nonneg (log (scale N)))
    linarith
  refine ⟨hlarge, k * log (scale N), rfl, mul_pos hk0 (by linarith), ?_, ?_⟩
  · rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  · linarith [mul_nonneg (exp_pos k).le (sq_nonneg (log (scale N)))]

theorem large_witness_of_failure (bad : ¬ QuasipolynomialDiameter.{u})
    {k : ℝ} (hk : 1 ≤ k) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (_ : IsSimpleGroup G),
      ¬ IsMulCommutative G ∧ ∃ S : Set G, Subgroup.closure S = ⊤ ∧
        ScaleWitness k (scale (Nat.card G)) (SimpleGraph.mulCayley S).diam := by
  by_contra none
  apply bad
  refine ⟨4 * exp k + k^2, by positivity, ?_⟩
  intro G grp fin simple na S gen
  by_contra! violation
  apply none
  refine ⟨G, grp, fin, simple, na, S, gen, scales_of_large_diameter hk ?_ violation⟩
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  exact Vtlean.FiniteSimple.diam_lt_order gen

end BabaiDiameter
