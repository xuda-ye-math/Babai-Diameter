import BabaiDiameter.LogLog.WindowResolvent
import BabaiDiameter.LogLog.WindowPrefix
import BabaiDiameter.LogLog.WindowRun

/-! The energy of a smoothed center on the original alphabet. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Window
open Matrix Finset Real Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
theorem unif_symmetric {A : Finset G} (a : Admissible A) {ne : A.Nonempty} :
    SymmetricLaw (unifOn A ne) := by
  classical
  intro s
  have inv : s⁻¹ ∈ A ↔ s ∈ A := ⟨fun e => by simpa using a.inv _ e, a.inv s⟩
  simp only [mass_unifOn, inv]

theorem scaled_minkowski (σ : Law G) {T r s : ℝ} (tp : 0 ≤ T) (rp : 0 < r) (sp : 0 < s)
    (u v : G → ℝ) (hu : T * stepEnergy σ u ≤ r^2) (hv : T * stepEnergy σ v ≤ s^2) :
    T * stepEnergy σ (u+v) ≤ (r+s)^2 := by
  have h (g : G) : r*s*displacement (u+v) g ^ 2 ≤
      (r+s)*(s*displacement u g^2 + r*displacement v g^2) := by
    have e : displacement (u+v) g ≤ displacement u g + displacement v g := by
      simp only [← increment_norm, increment_add]
      exact l2Norm_add_le _ _
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (l2Norm_nonneg _) e 2) (mul_pos rp sp).le).trans
    linear_combination sq_nonneg (s * displacement u g - r * displacement v g)
  have m := σ.ex_mono h
  simp only [Law.ex_const_mul, Law.ex_add] at m
  change r*s*stepEnergy σ (u+v) ≤ (r+s)*(s*stepEnergy σ u + r*stepEnergy σ v) at m
  apply le_of_mul_le_mul_left _ (mul_pos rp sp)
  linear_combination T * m + ((r+s)*s) * hu + ((r+s)*r) * hv

variable {k X : ℝ} (reg : Regime k X)
include reg

theorem walkScale_two : 2 ≤ walkScale k X := by
  have h : 2 ≤ radiusScale k X := by linarith only [reg.scale_large]
  rw [walkScale_eq]
  exact h.trans (le_self_pow₀ (one_le_two.trans h) (by decide))

theorem smooth_center_gain (σ : Law G) (sym : SymmetricLaw σ) (t : ℕ) (ht : (t:ℝ) = X^5)
    (z : G → ℝ) (zn : l2Norm z ≤ 4/X) :
    X^5 * walkScale k X * stepEnergy σ (smooth σ reg.walkScale_large t z) ≤ (6/X)^2 := by
  have xp := reg.positive
  have g := smooth_gain σ reg.walkScale_large sym z t
  rw [ht] at g
  have a : walkScale k X ≤ 2 * (walkScale k X - 1) := by
    linarith only [walkScale_two reg]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ X^5))
    (stepEnergy_nonneg _ _)).trans
  have h : 2 * (4/X)^2 ≤ (6/X)^2 := by
    rw [div_pow, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  linear_combination 2 * g + 2 * pow_le_pow_left₀ (l2Norm_nonneg z) zn 2 + h

theorem smooth_old_bounds (σ : Law G) (sym : SymmetricLaw σ) (t : ℕ) (ht : (t:ℝ) = X^5)
    (v z : G → ℝ) (zn : l2Norm z ≤ 4/X) {D : ℝ} (dp : 1/X ≤ D)
    (d : X^5 * walkScale k X * stepEnergy σ v ≤ D^2) :
    let w := smooth σ reg.walkScale_large t (v+z)
    l2Norm (w-v) ≤ D+4/X ∧ X^5 * walkScale k X * stepEnergy σ w ≤ (D+6/X)^2 := by
  have xp := reg.positive
  have hp : 0 < D := (one_div_pos.mpr xp).trans_le dp
  have wp := zero_lt_one.trans reg.walkScale_large
  intro w
  unfold w
  rw [smooth_add]
  constructor
  · have m := smooth_motion σ reg.walkScale_large sym v t
    rw [ht] at m
    rw [add_sub_right_comm]
    exact (l2Norm_add_le _ _).trans (add_le_add (le_of_sq_le_sq (m.trans d) hp.le)
      ((smooth_contract σ reg.walkScale_large z t).trans zn))
  · refine scaled_minkowski σ (by positivity) hp (by positivity) _ _ ?_
      (smooth_center_gain reg σ sym t ht z zn)
    exact (mul_le_mul_of_nonneg_left (smooth_energy σ reg.walkScale_large sym v t)
      (by positivity : 0 ≤ X^5 * walkScale k X)).trans d

end BabaiDiameter.LogLog.Window
