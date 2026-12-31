import BabaiDiameter.LogLog.WindowResolventBasic

/-! Dirichlet forms for the walk and the energy gain after resolvent averaging. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Window
open Matrix Finset Real
variable {G : Type} [Group G] [Fintype G]

variable (σ : Law G) {a : ℝ} (ha : 1 < a) (sym : SymmetricLaw σ)
include sym

theorem step_eq_bias (v : G → ℝ) :
    stepEnergy σ v = -2 * (bias σ v ⬝ᵥ v) := by
  have eq := energy_smul σ v 2
  rw [two_smul, energy_change sym] at eq
  linarith only [eq]

theorem bias_pair_le (u v : G → ℝ) (h : stepEnergy σ u ≤ stepEnergy σ v) :
    -2 * (bias σ u ⬝ᵥ v) ≤ stepEnergy σ v := by
  have nn := stepEnergy_nonneg σ (u + -v)
  have neg := energy_smul σ v (-1)
  rw [neg_one_smul] at neg
  rw [energy_change sym, dotProduct_neg, neg] at nn
  linarith only [h, nn]

theorem mix_energy (v : G → ℝ) :
    stepEnergy σ (mix (geometric σ ha) v) ≤ stepEnergy σ v := by
  let u := mix (geometric σ ha) v
  have e := energy_change sym u (v-u)
  have eq : v-u = -((a-1) • bias σ u) := by
    rw [← neg_sub, mix_renewal σ ha v]
  rw [add_sub_cancel, eq, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    dotProduct_self_eq_l2Norm_sq] at e
  change stepEnergy σ u ≤ stepEnergy σ v
  have nn := mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg (l2Norm (bias σ u)))
  linarith only [e, nn, stepEnergy_nonneg σ (-((a-1) • bias σ u))]

theorem mix_gain (v : G → ℝ) :
    let u := mix (geometric σ ha) v
    l2Norm u ^ 2 + (a-1)*stepEnergy σ u ≤ l2Norm v ^ 2 := by
  intro u
  have eq : v-u = -((a-1) • bias σ u) := by
    rw [← neg_sub, mix_renewal σ ha v]
  have e := l2Norm_add_sq_real (v-u) u
  rw [sub_add_cancel, eq, neg_dotProduct, smul_dotProduct, smul_eq_mul] at e
  rw [e, step_eq_bias σ sym u]
  linarith only [sq_nonneg (l2Norm (-((a-1) • bias σ u)))]

theorem smooth_energy (v : G → ℝ) (t : ℕ) :
    stepEnergy σ (smooth σ ha t v) ≤ stepEnergy σ v := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [smooth_succ]
    exact (mix_energy σ ha sym _).trans ih

theorem smooth_gain_add (v : G → ℝ) (t : ℕ) :
    l2Norm (smooth σ ha t v)^2 + (t:ℝ)*(a-1)*stepEnergy σ (smooth σ ha t v) ≤
      l2Norm v^2 := by
  induction t with
  | zero => simp only [smooth_zero, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ t ih =>
    rw [smooth_succ, Nat.cast_succ]
    apply le_trans _ ih
    have g := mix_gain σ ha sym (smooth σ ha t v)
    have de := mul_le_mul_of_nonneg_left (mix_energy σ ha sym (smooth σ ha t v))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.mpr ha.le))
    linear_combination g + de

theorem smooth_gain (v : G → ℝ) (t : ℕ) :
    (t:ℝ)*(a-1)*stepEnergy σ (smooth σ ha t v) ≤ l2Norm v^2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (smooth_gain_add σ ha sym v t)

end BabaiDiameter.LogLog.Window
