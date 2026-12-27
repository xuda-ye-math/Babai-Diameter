import BabaiDiameter.Second.Stable

/-! The positive form bounds both mixed terms of the residual coefficient. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Stage
open Matrix HS Real Moments Averaging
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t p η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {ρ : Law (Law G)}
  (a : Stage T M γ t p η ρ)
include a

theorem cross_left {x : G} (hx : x ∈ V.sets p) :
    ‖pair (op ρ M*γ) (M x*γ)‖ ≤ (1+η)*t := by
  apply (cross ρ M _ _).trans
  linarith only [a.upper_one,a.upper hx]

theorem cross_right {x : G} (hx : x ∈ V.sets p) :
    ‖pair γ (M x*(op ρ M*γ))‖ ≤ (1+η)*t := by
  rw [pair_swap,RCLike.norm_conj,pair_adj,← a.e.model.adjoint x (a.dom hx)]
  exact a.cross_left (V.inv hx)

theorem residual_test (pp : 2 ≤ p) {x : G} (hx : x ∈ T.X) :
    ‖pair (γ-op ρ M*γ) (M x*(γ-op ρ M*γ))‖ ≤ 5*t := by
  have mem := V.mono pp (T.subset hx)
  have first := a.e.tested hx
  rw [state_pair] at first
  have last := pair_le (op ρ M*γ) (M x*(op ρ M*γ))
  rw [a.e.model.act (a.dom mem),← sq] at last
  rw [Matrix.mul_sub,sub_pair,pair_sub,pair_sub]
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  linarith only [first,a.cross_right mem,a.cross_left mem,last,a.component.2,
    mul_le_mul_of_nonneg_right a.param.small a.e.pos.le,a.e.pos]

theorem residual_bound {c : ℝ} (cp : 0 < c) (ts : t ≤ 1-c) (small : η ≤ c/100)
    (pp : 2 ≤ p) :
    ∃ d : ℝ, 0 < d ∧ c/2 ≤ d^2 ∧ d ≤ 1 ∧
    ∃ ξ : Matrix I J ℂ, ξ.frobeniusNorm = 1 ∧ γ-op ρ M*γ = d • ξ ∧
      maxCoeff M T.X (ξ*ξᴴ) ≤ 10*t/c := by
  let r := γ-op ρ M*γ
  let d := r.frobeniusNorm
  have bound : c/2 ≤ d^2 := by
    change c/2 ≤ (γ-op ρ M*γ).frobeniusNorm^2
    linarith only [ts,a.residual_size.1,cp,small,
      mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith) a.param.pos.le]
  have dp : 0 < d :=
    lt_of_le_of_ne (frobeniusNorm_nonneg _) (by intro eq; rw [← eq] at bound; linarith)
  have du : d ≤ 1 := by
    have h := a.valid.split_le γ
    rw [a.e.unit] at h
    apply (sq_le_sq₀ dp.le zero_le_one).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  let ξ := d⁻¹ • r
  refine ⟨d,dp,bound,du,ξ,?_,?_,?_⟩
  · rw [show ξ = d⁻¹ • r from rfl,frobeniusNorm_real_smul,abs_of_pos (inv_pos.mpr dp)]
    exact inv_mul_cancel₀ dp.ne'
  · exact (smul_inv_smul₀ dp.ne' r).symm
  · apply maxCoeff_le (by have := a.e.pos; positivity)
    intro x hx _
    rw [state_pair,show ξ = d⁻¹ • r from rfl,Matrix.mul_smul,HS.pair,
      conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      trace_smul,trace_smul,norm_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr dp),← mul_assoc,← sq,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ cp]
    apply le_trans (mul_le_mul_of_nonneg_right (a.residual_test pp hx) cp.le)
    linarith only [mul_le_mul_of_nonneg_right bound a.e.pos.le]

end BabaiDiameter.Testing.Stage
