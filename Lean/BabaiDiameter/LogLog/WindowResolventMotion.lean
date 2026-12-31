import BabaiDiameter.LogLog.WindowResolventEnergy

/-! Control of the geometric displacement moment and the motion of a smoothed vector. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Window
open Matrix Finset Real
variable {G : Type} [Group G] [Fintype G]

variable (σ : Law G) {a : ℝ} (ha : 1 < a) (sym : SymmetricLaw σ)
include sym

theorem geometric_moment (v : G → ℝ) :
    stepEnergy (geometric σ ha) v ≤ a * stepEnergy σ v := by
  rw [step_eq_bias _ (geometric_symmetric sym ha), ← mix_sub, mix_renewal,
    smul_dotProduct, smul_eq_mul]
  have h := bias_pair_le σ sym _ v (mix_energy σ ha sym v)
  have e := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha.le)
  linear_combination e + stepEnergy_nonneg σ v

theorem smooth_pair (v : G → ℝ) (t : ℕ) :
    -2 * ((smooth σ ha t v - v) ⬝ᵥ v) ≤ (t:ℝ)*(a-1)*stepEnergy σ v := by
  induction t with
  | zero => simp [smooth_zero]
  | succ t ih =>
    have e := bias_pair_le σ sym _ v (smooth_energy σ ha sym v (t+1))
    have h := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr ha.le)
    have eq : smooth σ ha (t+1) v - v =
        (a-1) • bias σ (smooth σ ha (t+1) v) + (smooth σ ha t v - v) := by
      rw [smooth_succ, ← mix_renewal, sub_add_sub_cancel]
    rw [eq, add_dotProduct, smul_dotProduct, smul_eq_mul, Nat.cast_succ]
    linear_combination ih + h

theorem smooth_motion (v : G → ℝ) (t : ℕ) :
    l2Norm (smooth σ ha t v - v) ^ 2 ≤ (t:ℝ) * a * stepEnergy σ v := by
  have h := smooth_pair σ ha sym v t
  rw [sub_dotProduct, dotProduct_self_eq_l2Norm_sq] at h
  have contract := pow_le_pow_left₀ (l2Norm_nonneg _) (smooth_contract σ ha v t) 2
  rw [l2Norm_sub_sq_real]
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (stepEnergy_nonneg σ v)
  linear_combination h + contract + nn

end BabaiDiameter.LogLog.Window
