import BabaiDiameter.LogLog.CycloRational
import BabaiDiameter.LogLog.CycloGap

/-! Entrywise control of a large power gives a bound on every eigenvalue. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Module.End Real Finset

variable {n D Z m : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {z : ℂ}

theorem power_radius (eig : (complexify n A).HasEigenvalue z) {B : ℝ} (pos : 0 ≤ B)
    (bound : ∀ i j, |(((A^m) i j : ℚ):ℝ)| ≤ B) : ‖z‖^m ≤ n*B := by
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv.2
  obtain ⟨i,_,maximal⟩ := univ.exists_max_image (fun i => ‖v i‖) ⟨k,mem_univ _⟩
  have vp : 0 < ‖v i‖ := (norm_pos_iff.mpr (show v k ≠ 0 from hk)).trans_le
    (maximal k (mem_univ _))
  have eq := congrFun (hv.pow_apply m).symm i
  rw [Pi.smul_apply,smul_eq_mul,← map_pow,complexify_apply,Matrix.toLin'_apply] at eq
  apply (mul_le_mul_iff_left₀ vp).mp
  rw [← norm_pow,← norm_mul,eq,Matrix.mulVec,dotProduct]
  apply (norm_sum_le _ _).trans
  have term (j : Fin n) (_ : j ∈ univ) :
      ‖(A^m).map (algebraMap ℚ ℂ) i j * v j‖ ≤ B * ‖v i‖ := by
    rw [norm_mul,Matrix.map_apply]
    exact mul_le_mul ((Complex.norm_ratCast _).le.trans (bound i j))
      (maximal j (mem_univ _)) (norm_nonneg _) pos
  apply (sum_le_sum term).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]

theorem radius_log (large : 10^10 ≤ Z) (dim : n ≤ 2*Z)
    (eig : (complexify n A).HasEigenvalue z) (big : 1 < ‖z‖)
    (bound : ∀ i j, |(((A^(Z^6)) i j : ℚ):ℝ)| ≤ exp (20*(Z:ℝ)^2)) :
    (Z:ℝ)^6 * log ‖z‖ ≤ 22*(Z:ℝ)^2 := by
  have one : 1 ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z by omega)
  have size : (n:ℝ) ≤ 2*(Z:ℝ) := by exact_mod_cast dim
  have d : (n:ℝ) ≤ exp (2*(Z:ℝ)^2) := by
    linarith only [size,le_self_pow₀ one (by decide : 2 ≠ 0),add_one_le_exp (2*(Z:ℝ)^2)]
  have hi := (power_radius eig (exp_pos _).le bound).trans
    (mul_le_mul_of_nonneg_right d (exp_pos _).le)
  have l := log_le_log (pow_pos (zero_lt_one.trans big) _) hi
  rw [Real.log_pow,Nat.cast_pow,← exp_add,log_exp] at l
  linarith only [l]

end BabaiDiameter.LogLog.Cyclo
