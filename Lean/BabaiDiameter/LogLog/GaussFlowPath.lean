import BabaiDiameter.LogLog.GaussFlowEntropy

/-! Uniform bounds on the score matrices along the Gaussian rotation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

structure Setup (A : Λ → Matrix I I ℂ) (K : ℝ) : Prop where
  big : 10^30 ≤ K
  pd : ∀ i, (A i).PosDef
  lo : ∀ i, (1/K^4) • (1:Matrix I I ℂ) ≤ A i
  hi : ∀ i, A i ≤ (1000*K) • (1:Matrix I I ℂ)

def path (θ : ℝ) (i : Λ) := smooth (A i) (sin θ) (cos θ)

omit [Fintype I] [Fintype Λ] in
theorem path_zero : path A 0 = fun _ => 1 := by
  ext1 i
  simp [path,smooth]

omit [Fintype I] [Fintype Λ] in
theorem path_end : path A (π/2) = A := by
  ext1 i
  simp [path,smooth]

theorem op_bound (T : Matrix I I ℂ) (z : E I) :
    ‖applyM T z‖ ≤ T.opNorm*‖z‖ :=
  by
    have h := l2Norm_mulVec_le T z.ofLp
    rw [l2Norm_eq_norm_toLp,l2Norm_eq_norm_toLp] at h
    exact h

theorem inverse_bound {T : Matrix I I ℂ} (pd : T.PosDef) {d : ℝ} (dp : 0 < d)
    (lo : (1/d) • (1 : Matrix I I ℂ) ≤ T) : T⁻¹.opNorm ≤ d := by
  rw [←pd.cfc_inv]
  apply ((pd.isHermitian.isDiagonalization_cfc (fun t => t⁻¹)).opNorm_le_iff dp.le).mpr
  intro i
  have le := pd.isHermitian.smul_one_le_iff.mp lo i
  rw [abs_of_pos (inv_pos.mpr ((one_div_pos.mpr dp).trans_le le))]
  rw [one_div] at le
  exact (inv_le_comm₀ ((inv_pos.mpr dp).trans_le le) dp).mpr le

namespace Setup
variable {A : Λ → Matrix I I ℂ} {K : ℝ} (s : Setup A K)
include s
omit [Fintype Λ]

omit [Fintype I] in
theorem Kbig : 10000 ≤ K := by linarith only [s.big]
omit [Fintype I] in
theorem K1 : 1 ≤ K := by linarith only [s.Kbig]
omit [Fintype I] in
theorem Kp : 0 < K := zero_lt_one.trans_le s.K1

omit [Fintype I] in
theorem path_pd (θ : ℝ) (i : Λ) : (path A θ i).PosDef :=
  Rotation.smooth_pos (s.pd i) (sin_sq_add_cos_sq _)

theorem path_lo (θ : ℝ) (i : Λ) : (1/K^4) • (1:Matrix I I ℂ) ≤ path A θ i := by
  let D := (1/K^4) • (1:Matrix I I ℂ)
  have h : D ≤ 1 := by
    have t := smul_le_smul_of_nonneg_right
      (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ s.K1 (n:=4)))
      (zero_le_one : (0:Matrix I I ℂ) ≤ 1)
    simpa only [div_one,one_smul] using t
  have b := add_le_add (smul_le_smul_of_nonneg_left (s.lo i) (sq_nonneg (sin θ)))
    (smul_le_smul_of_nonneg_left h (sq_nonneg (cos θ)))
  change sin θ ^ 2 • D + cos θ ^ 2 • D ≤ path A θ i at b
  rwa [←add_smul,sin_sq_add_cos_sq,one_smul] at b

theorem cap (θ : ℝ) (i : Λ) : (1-(path A θ i)⁻¹).opNorm ≤ K^5 := by
  apply (opNorm_sub_le _ _).trans
  have inv := inverse_bound (s.path_pd θ i) (pow_pos s.Kp _) (s.path_lo θ i)
  refine (add_le_add opNorm_one_le inv).trans ?_
  have p := mul_le_mul_of_nonneg_right (show 2 ≤ K by linarith only [s.Kbig])
    (pow_nonneg s.Kp.le 4)
  linarith only [p,one_le_pow₀ s.K1 (n := 4)]

end Setup
end Flow

end BabaiDiameter.LogLog.Gauss
