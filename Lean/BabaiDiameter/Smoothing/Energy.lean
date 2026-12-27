import BabaiDiameter.Smoothing.Stability

/-! Commutator estimates for the common smoothed matrix. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real

theorem UnitaryAction.resolvent_bound {G I : Type*} [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] (U : UnitaryAction G I) (μ : Law G)
    {a F : ℝ} (ha : 1 < a) (large : 2 ≤ a) {A : Matrix I I ℂ} (le : A.frobeniusNorm ≤ F) :
    U.actionEnergy μ (U.resolvent μ ha A) ≤ 4 * F^2 / a := by
  rw [le_div_iff₀ (zero_lt_one.trans ha)]
  linarith only [U.resolvent_energy μ ha A,pow_le_pow_left₀ (frobeniusNorm_nonneg _) le 2,
    mul_le_mul_of_nonneg_right large (U.actionEnergy_nonneg μ (U.resolvent μ ha A))]

namespace FailedWindow.Selected
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m) (hl : 1 < l)

theorem smoothed_auxiliary :
    (regularAction G).actionEnergy h.letters (s.smoothed hl) ≤
      4 * s.value ^ 2 / radiusScale k X ^ 196 := by
  have reg := h.critical.regime
  have le : 2 ≤ smoothingScale k X := by
    rw [smoothingScale_eq]
    exact reg.scale_two.trans (le_self_pow₀ h.critical.radius_exceeds.le (by decide))
  rw [← smoothingScale_eq]
  exact (regularAction G).resolvent_bound h.letters reg.smooth_large le (s.first_norm hl)

theorem smoothed_step (large : 2 ≤ l) :
    (regularAction G).actionEnergy s.stepLaw (s.smoothed hl) ≤ 8 * s.value ^ 2 / l := by
  have reg := h.critical.regime
  apply ((regularAction G).actionEnergy_average s.stepLaw h.smoothing_symmetry
    s.conjugation (s.firstMoment hl)).trans
  have le := (regularAction G).resolvent_bound s.stepLaw hl large s.original_norm
  have b := mul_le_mul (smoothingCost_upper reg.scale_two) le
    ((regularAction G).actionEnergy_nonneg _ _) (by norm_num)
  exact b.trans_eq (by ring)

end FailedWindow.Selected
end BabaiDiameter
