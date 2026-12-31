import BabaiDiameter.LogLog.BridgeVolumeFamily
import Mathlib.Analysis.InnerProductSpace.NormDet

/-! The volume of a linear image as a product of squared lengths on a suitable basis. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Volume
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {p d : ℕ}

theorem singular_product (f : X →ₗ[ℝ] E d) (hp : Module.finrank ℝ X = p) :
    ∃ b : OrthonormalBasis (Fin p) ℝ X, f.normDet ^ 2 = ∏ i, ‖f (b i)‖^2 := by
  let sym := LinearMap.isSymmetric_adjoint_comp_self f
  let b := sym.eigenvectorBasis hp
  refine ⟨b, ?_⟩
  have eq : f.normDet ^ 2 = LinearMap.det ((LinearMap.adjoint f).comp f) := f.normDet_sq
  rw [eq, sym.det_eq_prod_eigenvalues hp]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : LinearMap.adjoint f (f (b i)) = sym.eigenvalues hp i • b i :=
    sym.apply_eigenvectorBasis hp i
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, e, real_inner_smul_left,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  rfl

theorem product_bound (z : Fin p → ℝ) (nn : ∀ i, 0 ≤ z i) {r : ℝ}
    (bound : ∑ i, z i ≤ p * exp r) : ∏ i, z i ≤ exp (p * r) := by
  have h (i : Fin p) : z i ≤ exp (r + (z i/exp r - 1)) := by
    rw [exp_add]
    have a := add_one_le_exp (z i/exp r - 1)
    rw [sub_add_cancel, div_le_iff₀ (exp_pos _), mul_comm] at a
    exact a
  apply (Finset.prod_le_prod₀ (fun i _ => nn i) (fun i _ => h i)).trans
  rw [← exp_sum,exp_le_exp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith only [(div_le_iff₀ (exp_pos _)).mpr bound]

end Volume

end BabaiDiameter.LogLog.Bridge
