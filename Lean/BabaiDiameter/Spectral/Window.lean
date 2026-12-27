import BabaiDiameter.Smoothing.Energy
import BabaiDiameter.Spectral.Intertwiner
import BabaiDiameter.Spectral.Extremal

/-! Fixing the common cut at an arbitrary allowed scale. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped ComplexOrder
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m}

structure CutData (s : h.Selected i j m) (l : ℝ) : Prop where
  lower : radiusScale k X ^ 20 ≤ l
  upper : l ≤ radiusScale k X ^ 30
  small : selectionError k ≤ 1/100

namespace CutData
variable (c : CutData s l)

include c in
theorem two : 2 ≤ l :=
  (h.critical.regime.scale_two.trans
    (le_self_pow₀ h.critical.radius_exceeds.le (by decide : 20 ≠ 0))).trans c.lower

include c in
theorem large : 1 < l := lt_of_lt_of_le (by norm_num) c.two

noncomputable def first := s.firstMoment c.large
noncomputable def second := s.smoothed c.large

theorem first_positive : c.first.PosSemidef := s.first_pos _
theorem second_positive : c.second.PosSemidef := s.smoothed_pos _
theorem first_trace : c.first.trace.re = s.value := s.first_trace _
theorem second_trace : c.second.trace.re = s.value := s.smoothed_trace _

variable [IsSimpleGroup G]

theorem threshold :
    ∃ t : ℝ, 2*s.value/r ≤ t ∧ t ≤ 3*s.value/r ∧
      ∀ x, s.value / X^6 ≤ |c.second_positive.isHermitian.eigenvalues x - t| :=
  spectral_threshold h.critical.regime c.second_positive c.second_trace (s.value_positive c.small)
    (by linarith only [h.rank_min]) h.rank_max

noncomputable def level := c.threshold.choose
noncomputable def E := spectralCut c.second c.level
noncomputable def E₀ := spectralCut c.first c.level

theorem level_low : 2*s.value/r ≤ c.level := c.threshold.choose_spec.1
theorem level_high : c.level ≤ 3*s.value/r := c.threshold.choose_spec.2.1

theorem separated (x : G) :
    s.value / X^6 ≤ |c.second_positive.isHermitian.eigenvalues x - c.level| :=
  c.threshold.choose_spec.2.2 x

theorem projection : IsStarProjection c.E := cut_projection c.second_positive.isHermitian _
theorem projection₀ : IsStarProjection c.E₀ := cut_projection c.first_positive.isHermitian _

theorem rank : c.E.rank < r :=
  cut_rank c.second_positive c.second_trace (s.value_positive c.small)
    (by linarith only [h.rank_min]) c.level_low

theorem distance : (c.E - c.E₀).frobeniusNorm ≤ 6 * X^6 / radiusScale k X := by
  have xp := h.critical.regime.positive
  have vp := s.value_positive c.small
  have qp := h.critical.radius_exceeds
  apply le_of_mul_le_mul_left _ (show 0 < s.value / X^6 by positivity)
  apply ((cut_distance c.second_positive.isHermitian c.first_positive.isHermitian
    (by positivity) c.separated).trans (s.smoothing c.small c.large)).trans_eq
  field_simp

theorem rank_eq : c.E.rank = c.E₀.rank := by
  have reg := h.critical.regime
  have qp := h.critical.radius_exceeds
  apply projection_rank_eq c.projection c.projection₀
  apply c.distance.trans_lt
  rw [div_lt_one (by positivity)]
  apply lt_of_lt_of_le _ (reg.dominates_fixed (m:=7) (by norm_num))
  rw [pow_succ X 6,mul_comm 6]
  exact mul_lt_mul_of_pos_left (by linarith [reg.large]) (pow_pos reg.positive _)

theorem complement :
    ((1-c.E₀) * c.first * (1-c.E₀)).opNorm ≤ 3*s.value/r :=
  (cut_complement c.first_positive
    (le_trans (by have := s.value_nonneg; positivity) c.level_low)).trans c.level_high

theorem mass_le : hs c.first c.E₀ ≤ hs s.original c.E₀ :=
  cut_mass (regularAction G) s.stepLaw c.large c.first_positive.isHermitian c.level

end CutData
end BabaiDiameter
