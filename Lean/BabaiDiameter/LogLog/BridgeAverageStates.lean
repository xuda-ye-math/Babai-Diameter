import BabaiDiameter.LogLog.BridgeAverageSeparate

/-! Compactness and convexity of the admissible states, and normalized projections. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical

namespace Averaging
variable {I X : Type} [Fintype I] [DecidableEq I]

def allowed (I : Type) [Fintype I] (ν : ℝ) : Set (Matrix I I ℂ) :=
  {ρ | Quantum.State ρ ∧ ν*ρ.opNorm ≤ 1}

open scoped Matrix.Norms.L2Operator in
omit [DecidableEq I] in
theorem compact (ν : ℝ) : IsCompact (allowed I ν) := by
  have op : Continuous (fun ρ : Matrix I I ℂ => ρ.opNorm) := by
    simp_rw [Matrix.opNorm_eq_norm]
    exact continuous_norm
  exact states_compact.inter_right (isClosed_le (continuous_const.mul op) continuous_const)

omit [DecidableEq I] in
theorem convex {ν : ℝ} (vp : 0 < ν) : Convex ℝ (allowed I ν) := by
  rintro x ⟨⟨px,tx⟩,cx⟩ y ⟨⟨py,ty⟩,cy⟩ a b ha hb h
  refine ⟨⟨(px.smul ha).add (py.smul hb),?_⟩,?_⟩
  · rw [trace_add,trace_smul,trace_smul,tx,ty,←add_smul,h,one_smul]
  · apply le_trans (mul_le_mul_of_nonneg_left (opNorm_add_le _ _) vp.le)
    rw [opNorm_real_smul,opNorm_real_smul,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left cx ha,mul_le_mul_of_nonneg_left cy hb,h]

omit [DecidableEq I] in
theorem normalize {P : Matrix I I ℂ} (pp : IsStarProjection P) {ν d : ℝ}
    (tr : P.trace = (d : ℂ)) (vp : 0 < ν) (le : ν ≤ d) : d⁻¹ • P ∈ allowed I ν := by
  have dp := vp.trans_le le
  refine ⟨⟨pp.posSemidef.smul (inv_pos.mpr dp).le,?_⟩,?_⟩
  · rw [trace_smul,tr,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast dp.ne')]
  · rw [opNorm_real_smul,abs_of_pos (inv_pos.mpr dp),←mul_assoc,←div_eq_mul_inv]
    exact (mul_le_of_le_one_left (opNorm_nonneg _) ((div_le_one dp).mpr le)).trans pp.opNorm_le_one

theorem nonempty {ν : ℝ} (vp : 0 < ν) (le : ν ≤ (Fintype.card I:ℝ)) :
    (allowed I ν).Nonempty := by
  exact ⟨_, normalize (IsStarProjection.one (Matrix I I ℂ)) (by simp) vp le⟩

end Averaging

end BabaiDiameter.LogLog.Bridge
