import BabaiDiameter.Spectral.Window

/-! Bounds for both step laws after the spectral cut. The auxiliary
alphabet controls the whole window, hence the same commutator works here. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def cutError (k X : ℝ) := X^10 / exp (98 * (k * log X))

theorem cutError_eq (k X : ℝ) : cutError k X = X^10 / radiusScale k X ^ 98 := by
  rw [cutError,radiusScale,← exp_nat_mul,Nat.cast_ofNat]

namespace Regime
variable {k X : ℝ} (reg : Regime k X)
include reg

theorem error_positive : 0 < cutError k X := by
  have qp : 0 < radiusScale k X := exp_pos _
  have xp := reg.positive
  rw [cutError_eq]
  positivity

theorem error_square : 80*X^13 / radiusScale k X ^ 196 ≤ cutError k X ^ 2 := by
  have qp : 0 < radiusScale k X := exp_pos _
  have xp := reg.positive
  have big : 80 ≤ X^7 := by
    linarith only [reg.large,le_self_pow₀ reg.xpos (by decide : 7 ≠ 0)]
  rw [cutError_eq]
  field_simp
  exact big

theorem leak_allowance : (⌈4*X⌉₊:ℝ) * cutError k X ≤ 1 / radiusScale k X ^ 6 := by
  have xp := reg.positive
  have qp : 1 ≤ radiusScale k X := by linarith only [reg.scale_two]
  have num : (⌈4*X⌉₊:ℝ) ≤ X^2 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*X),reg.large,
      mul_le_mul_of_nonneg_right reg.large xp.le]
  apply (mul_le_mul_of_nonneg_right num reg.error_positive.le).trans
  rw [cutError_eq]
  field_simp
  exact (reg.dominates_fixed (by norm_num : 12 ≤ 10^20)).trans (le_self_pow₀ qp (by decide))

end Regime

namespace CutData
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

theorem auxiliary_energy :
    (regularAction G).actionEnergy h.letters c.E ≤ 4 * X^12 / radiusScale k X ^ 196 := by
  have xp := h.critical.regime.positive
  have vp := s.value_positive c.small
  have p : 0 < s.value / X^6 := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  exact (((regularAction G).energy_cut c.second_positive.isHermitian p.le c.separated _).trans
    (s.smoothed_auxiliary c.large)).trans_eq (by field_simp)

theorem step_energy :
    (regularAction G).actionEnergy s.stepLaw c.E ≤ 8 * X^12 / l := by
  have xp := h.critical.regime.positive
  have vp := s.value_positive c.small
  have p : 0 < s.value / X^6 := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  exact (((regularAction G).energy_cut c.second_positive.isHermitian p.le c.separated _).trans
    (s.smoothed_step c.large c.two)).trans_eq (by field_simp)

theorem letter_speed {x : G} (hx : x ∈ A) : (regularAction G).speed c.E x ≤ cutError k X := by
  have reg := h.critical.regime
  have xp := reg.positive
  have qp := h.critical.radius_exceeds
  have cp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have le := c.auxiliary_energy
  rw [UnitaryAction.actionEnergy,FailedWindow.letters,ex_unifOn,div_le_iff₀ cp] at le
  apply le_of_sq_le_sq _ reg.error_positive.le
  apply le_trans _ reg.error_square
  apply (single_le_sum (f:=fun y => (regularAction G).speed c.E y ^ 2)
    (fun y _ => sq_nonneg _) hx).trans
  apply le.trans
  apply (mul_le_mul_of_nonneg_left h.aux.small (by positivity : 0 ≤ 4*X^12/radiusScale k X ^ 196)).trans_eq
  ring

theorem leak {x : G} (hx : x ∈ dispBall v R) :
    (regularAction G).leak c.E x ≤ 1 / radiusScale k X ^ 6 := by
  have reg := h.critical.regime
  refine le_trans ((regularAction G).leak_word c.E (Nat.cast_nonneg _)
    reg.error_positive.le ?_ (h.aux.covers hx)) reg.leak_allowance
  intro a ha
  have le := c.letter_speed ha
  rw [UnitaryAction.speed_comm] at le
  rw [UnitaryAction.leak,← opNorm_eq_norm]
  exact (opNorm_le_frobeniusNorm _).trans le

theorem admissible (ne : c.E ≠ 0) :
    (regularAction G).AdmissibleProjection (dispBall v R) (radiusScale k X) r c.E :=
  ⟨c.projection,ne,c.rank,fun _ hx => c.leak hx⟩

theorem witness_motion :
    (regularAction G).motion c.E (h.witness i) ≤ 2 / radiusScale k X := by
  by_cases eq : c.E = 0
  · rw [eq,UnitaryAction.motion,UnitaryAction.defect,Matrix.mul_zero,norm_zero]
    exact div_nonneg (by norm_num) (exp_pos _).le
  exact (h.witness_spec s.depth.le).2.2 c.E (c.admissible eq)

end CutData
end BabaiDiameter
