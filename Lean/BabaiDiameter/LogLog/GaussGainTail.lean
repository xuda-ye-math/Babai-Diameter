import BabaiDiameter.LogLog.GaussBase
import BabaiDiameter.LogLog.CycleMatrix
import BabaiDiameter.LogLog.GaussFlowEntropy

/-! A quadratic penalty for large component likelihoods and its expected value. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss.Gain
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {K F : ℝ} {A : Matrix I I ℂ}

def penalty (F : ℝ) (A : Matrix I I ℂ) (z : E I) :=
  (32/F)^2 * (ll A z - Quantum.cost A 1)^2

theorem cost_one (A : Matrix I I ℂ) :
    Quantum.cost A 1 = (A-1).trace.re - log A.det.re := by
  simp [Quantum.cost,trace_sub]

theorem penalty_int (pd : A.PosDef) (F : ℝ) : Integrable (penalty F A) (law A) := by
  unfold penalty
  rw [cost_one]
  apply Integrable.const_mul
  by_cases h : A = 1
  · subst A
    simp [ll,applyM]
  · by_contra bad
    have e := (variance_exact pd).symm.trans (integral_undef bad)
    exact h (sub_eq_zero.mp (frobeniusNorm_eq_zero.mp (sq_eq_zero_iff.mp e)))

theorem penalty_value (pd : A.PosDef) (F : ℝ) :
    (∫ z, penalty F A z ∂law A) = (32/F)^2 * (A-1).frobeniusNorm^2 := by
  unfold penalty
  rw [cost_one,integral_const_mul,variance_exact pd]

theorem penalty_large (fp : 0 < F) (costs : Quantum.cost A 1 ≤ F/32)
    (z : E I) (gt : F/10 < ll A z) : 1 ≤ penalty F A z := by
  have e : 1 ≤ 32/F*(ll A z - Quantum.cost A 1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ fp]
    linarith only [gt,costs,fp]
  rw [penalty,← mul_pow]
  exact one_le_pow₀ e

theorem fluctuation (big : 10^30 ≤ K) (dim : (Fintype.card I:ℝ) ≤ F) (pd : A.PosDef)
    (hi : A ≤ (1000*K) • (1 : Matrix I I ℂ)) :
    (A-1).frobeniusNorm^2 ≤ (2000*K)^2 * F := by
  have kp : 0 < K := by linarith only [big]
  have op := (pd.posSemidef.opNorm_le_iff_le_smul_one (show 0 ≤ 1000*K by positivity)).mpr hi
  have bd : (A-1).opNorm ≤ 2000*K := by
    refine (opNorm_sub_le _ _).trans ((add_le_add op opNorm_one_le).trans ?_)
    linarith only [big]
  have e := (frobeniusNorm_le_opNorm_mul_sqrt_card (A-1)).trans
    (mul_le_mul_of_nonneg_right bd (sqrt_nonneg _))
  have s := pow_le_pow_left₀ (frobeniusNorm_nonneg _) e 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at s
  exact s.trans (mul_le_mul_of_nonneg_left dim (sq_nonneg _))

theorem tail_cost (big : 10^30 ≤ K) (large : K^80 ≤ F) :
    (32/F)^2 * ((2000*K)^2 * F) + exp (-(F/10)) ≤ 1/K^40 := by
  have k1 : 1 ≤ K := by linarith only [big]
  have kp := zero_lt_one.trans_le k1
  have fp : 0 < F := lt_of_lt_of_le (by positivity) large
  have low : exp (-(F/10)) ≤ 10/F := by
    have e := add_one_le_exp (F/10)
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) fp]
    linarith only [e]
  refine (add_le_add le_rfl low).trans ?_
  rw [show (32/F)^2 * ((2000*K)^2 * F) = (32^2 * (2000*K)^2)/F by field_simp,
    ← add_div,div_le_div_iff₀ fp (pow_pos kp _),one_mul]
  have coef : 32^2 * (2000*K)^2 + 10 ≤ K^3 := by
    have e := mul_le_mul_of_nonneg_right big (sq_nonneg K)
    have e' := one_le_pow₀ (n := 2) k1
    linarith only [e,e']
  refine (mul_le_mul_of_nonneg_right coef (pow_pos kp 40).le).trans ?_
  rw [← pow_add]
  exact (pow_le_pow_right₀ k1 (show 3+40 ≤ 80 by decide)).trans large

end BabaiDiameter.LogLog.Gauss.Gain
