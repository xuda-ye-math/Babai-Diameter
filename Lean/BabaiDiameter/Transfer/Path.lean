import BabaiDiameter.Transfer.Angle
import BabaiDiameter.Spectral.Admissible

/-! Both occupation laws have small angle with the previous commutator. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
variable {k X : ℝ}

namespace Regime
variable (reg : Regime k X)
include reg

theorem minor_room : 100*X^12 ≤ minorWeight k X * radiusScale k X := by
  have xp := reg.positive
  apply le_trans (b:=X^13)
  · rw [pow_succ X 12,mul_comm 100]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)
  rw [minorWeight,radiusScale,← exp_add,← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [reg.parameter_bounds.1,reg.log_pos]

theorem angle_room : 64*X^12 ≤ radiusScale k X := by
  have xp := reg.positive
  apply le_trans _ (reg.dominates_fixed (m:=13) (by norm_num))
  rw [pow_succ X 12,mul_comm 64]
  exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)

theorem smoothing_factor : walkScale k X / radiusScale k X ^ 188 = radiusScale k X ^ 12 := by
  have qp := reg.scale_two
  rw [walkScale_eq]
  field_simp

end Regime

namespace CutData
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

noncomputable def angle := (regularAction G).angle c.E (h.witness i)

theorem occupation_angle (ρ : Law G)
    (le : minorWeight k X * (regularAction G).actionEnergy
        (signedOrbit (convolve h.smoothLaw ρ) (h.witness i)) c.E ≤
        stepWeight k X m * (regularAction G).actionEnergy s.stepLaw c.E) :
    (ρ.ex fun g => c.angle g ^ 2) ≤ 1 / radiusScale k X ^ 7 := by
  let Q := radiusScale k X
  have reg := h.critical.regime
  have qp : 1 < Q := h.critical.radius_exceeds
  have xp := reg.positive
  have lp := zero_lt_one.trans c.large
  have mp := minorWeight_pos k X
  let b := exp (188 * (k*log X))
  have bq : b = Q^188 := by
    unfold Q b radiusScale
    rw [← exp_nat_mul,Nat.cast_ofNat]
  have a : 1 < b := one_lt_exp_iff.mpr (mul_pos (by norm_num) reg.parameter_positive)
  have fit : b ≤ walkScale k X := by
    unfold b walkScale
    rw [exp_le_exp]
    linarith only [reg.parameter_positive]
  have dm := geometric_shorter h.letters a reg.walkScale_large fit
  have f : walkScale k X / b = Q^12 := by rw [bq]; exact reg.smoothing_factor
  rw [f] at dm
  apply ((regularAction G).angle_compare c.E (h.witness i) h.symmetry a dm ρ).trans
  rw [bq]
  have u := le.trans (mul_le_mul (reg.stepWeight_upper s.weight_index.le)
    c.step_energy ((regularAction G).actionEnergy_nonneg _ _) (by norm_num))
  have v : 21/10 * (8 * X^12 / l) ≤ minorWeight k X * (1 / (4*Q^19)) := by
    have geom := mul_le_mul_of_nonneg_right reg.minor_room (by positivity : 0 ≤ Q^19)
    have size := mul_le_mul_of_nonneg_left c.lower mp.le
    change 100 * X^12 * Q^19 ≤ minorWeight k X * Q * Q^19 at geom
    change minorWeight k X * Q^20 ≤ minorWeight k X * l at size
    field_simp
    linarith only [geom,size,mul_pos (pow_pos xp 12) (pow_pos (zero_lt_one.trans qp) 19)]
  have w := le_of_mul_le_mul_left (u.trans v) mp
  apply (add_le_add (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 2*Q^12))
    (mul_le_mul_of_nonneg_left c.auxiliary_energy (by positivity : 0 ≤ 8*Q^188))).trans
  change 2*Q^12*(1/(4*Q^19)) + 8*Q^188*(4*X^12/Q^196) ≤ 1/Q^7
  field_simp
  linarith only [show 64*X^12 ≤ Q from reg.angle_room]

theorem path_angle :
    (s.primaryVisits.ex fun g => c.angle g ^ 2) ≤ 1 / radiusScale k X ^ 7 ∧
    (s.translatedVisits.ex fun g => c.angle g ^ 2) ≤ 1 / radiusScale k X ^ 7 := by
  have u := s.step_component (fun y => (regularAction G).speed c.E y ^ 2) (fun _ => sq_nonneg _)
  exact ⟨c.occupation_angle _ u.2.2.2.2.1,c.occupation_angle _ u.2.2.2.2.2⟩

end CutData
end BabaiDiameter
