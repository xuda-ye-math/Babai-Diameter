import BabaiDiameter.LogLog.PackingArrayMasks
import BabaiDiameter.LogLog.PackingArrayBounds

/-! Weighted separation of recorded phases by the local displacement gap. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {V : BallSystem G}
    {U : G →* Matrix I I ℂ} {ρ : Matrix I I ℂ} {k d T δ : ℝ} {Z : Finset G}
variable {J : Type} [Fintype J]

omit [DecidableEq I] in
private theorem comparison (A B R W : Matrix I I ℂ) {a b : ℂ} (u : ‖a‖ = 1) (v : ‖b‖ = 1) :
    ((A-B)*R).frobeniusNorm^2 ≤ 4*((A*R-a • R).frobeniusNorm^2+
      (B*R-b • R).frobeniusNorm^2+4*(R-W).frobeniusNorm^2+W.frobeniusNorm^2*‖a-b‖^2) := by
  have step := frobeniusNorm_sub_le_add_sub (A*R) (a • R) (B*R)
  have step' := frobeniusNorm_sub_le_add_sub (a • R) (b • R) (B*R)
  rw [← sub_smul,frobeniusNorm_smul,frobeniusNorm_sub_comm (b • R)] at step'
  have f := frobeniusNorm_add_le W (R-W)
  rw [add_sub_cancel] at f
  have g : ‖a-b‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [u,v]; norm_num)
  have tr := mul_le_mul_of_nonneg_left f (norm_nonneg (a-b))
  have bnd := mul_le_mul_of_nonneg_right g (frobeniusNorm_nonneg (R-W))
  rw [Matrix.sub_mul]
  have t : (A*R-B*R).frobeniusNorm ≤ (A*R-a • R).frobeniusNorm+
      (B*R-b • R).frobeniusNorm+2*(R-W).frobeniusNorm+W.frobeniusNorm*‖a-b‖ := by
    linarith only [step,step',tr,bnd]
  refine (pow_le_pow_left₀ (frobeniusNorm_nonneg _) t 2).trans ?_
  have quad (x y u v : ℝ) : (x+y+2*u+v)^2 ≤ 4*(x^2+y^2+4*u^2+v^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (2*u-v),sq_nonneg (x+y-2*u-v)]
  simpa only [mul_pow] using quad (A*R-a • R).frobeniusNorm (B*R-b • R).frobeniusNorm
    (R-W).frobeniusNorm (W.frobeniusNorm*‖a-b‖)

theorem Data.apart (h : Data V U ρ k d T δ) (b : I → J)
    {a c : G} (ne : a ≠ c) (within : a⁻¹*c ∈ V.sets T)
    (ua : ∀ j, Commute (U a) (mask b j)) (uc : ∀ j, Commute (U c) (mask b j))
    (ζ η : J → ℂ) (z : ∀ j, ‖ζ j‖ = 1) (e : ∀ j, ‖η j‖ = 1)
    (ea : (∑ j, (U a*(mask b j*CFC.sqrt ρ)-ζ j • (mask b j*CFC.sqrt ρ)).frobeniusNorm^2)
      ≤ err k)
    (ec : (∑ j, (U c*(mask b j*CFC.sqrt ρ)-η j • (mask b j*CFC.sqrt ρ)).frobeniusNorm^2)
      ≤ err k)
    (off : 2*Quantum.Cluster.off (CFC.sqrt ρ) b ≤ err k) :
    δ^2/100 ≤ ∑ j, (piece ρ b j).frobeniusNorm^2*‖ζ j-η j‖^2 := by
  apply separated h.big h.gap
  have low := h.sep _ within (fun eq => ne (inv_mul_eq_one.mp eq))
  rw [← isometry (h.uni a),← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,← map_mul,
    mul_inv_cancel_left,Matrix.sub_mul,frobeniusNorm_sub_comm,← Matrix.sub_mul] at low
  refine (pow_le_pow_left₀ (div_nonneg (delta_pos h.big h.gap).le (by norm_num)) low 2).trans ?_
  rw [← split _ b]
  have crossing := (crossing_cost ρ b).trans off
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add ea ec) (mul_le_mul_of_nonneg_left crossing
      (by norm_num : (0:ℝ) ≤ 4))) le_rfl) (by norm_num : (0:ℝ) ≤ 4))
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← Matrix.mul_assoc,← ((ua j).sub_left (uc j)).eq,Matrix.mul_assoc]
  exact comparison _ _ _ _ (z j) (e j)

end BabaiDiameter.LogLog.Packing.Spectral
