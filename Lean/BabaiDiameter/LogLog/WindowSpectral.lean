import BabaiDiameter.LogLog.WindowRotation
import BabaiDiameter.Spectral.Admissible

/-! Stability of the original moment in trace norm and of the first
geometric average in Hilbert-Schmidt norm. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Run.Selected
open Matrix Real
open scoped ComplexOrder
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

noncomputable def original := jumpMoment s.stepLaw s.vector

noncomputable def firstMoment (hl : 1 < l) := (regularAction G).resolvent s.stepLaw hl s.original

noncomputable def smoothed (hl : 1 < l) :=
  (regularAction G).average h.smoothingLaw (s.firstMoment hl)

theorem original_norm : s.original.frobeniusNorm ≤ s.value := jumpMoment_norm _ _
theorem first_norm (hl : 1 < l) : (s.firstMoment hl).frobeniusNorm ≤ s.value :=
  ((regularAction G).average_contraction _ _).trans s.original_norm

theorem original_trace : s.original.trace.re = s.value := jumpMoment_trace _ _
theorem first_trace (hl : 1 < l) : (s.firstMoment hl).trace.re = s.value :=
  ((regularAction G).average_trace _ _).trans s.original_trace

theorem smoothed_trace (hl : 1 < l) : (s.smoothed hl).trace.re = s.value :=
  ((regularAction G).average_trace _ _).trans (s.first_trace hl)

theorem original_pos : s.original.PosSemidef := jumpMoment_pos _ _
theorem first_pos (hl : 1 < l) : (s.firstMoment hl).PosSemidef :=
  (regularAction G).average_pos _ s.original_pos
theorem smoothed_pos (hl : 1 < l) : (s.smoothed hl).PosSemidef :=
  (regularAction G).average_pos _ (s.first_pos hl)

variable (small : selectionError k ≤ 1/100)
include small

theorem rotation_distance :
    ((regularAction G).average h.smoothingLaw s.original -
      jumpMoment (conjugateLaw h.smoothingLaw s.stepLaw) s.vector).traceNorm ≤
        6 * s.value / radiusScale k X ^ 2 := by
  have qp := h.radius_exceeds
  have vp := s.value_positive small
  have le := smoothingCost_upper h.reg.scale_two
  have mass : 2 * (s.value + smoothingCost (radiusScale k X) * s.value) ≤ 6 * s.value := by
    linarith only [mul_le_mul_of_nonneg_right le vp.le]
  have nn : 0 ≤ 2 * (s.value + smoothingCost (radiusScale k X) * s.value) :=
    mul_nonneg (by norm_num) (add_nonneg vp.le
      (mul_nonneg (zero_le_one.trans (smoothingCost_lower _)) vp.le))
  apply le_of_sq_le_sq _ (by positivity)
  apply (rotated_difference s.conjugation s.vector).trans
  exact (mul_le_mul (s.rotation_cost small) mass nn (by positivity)).trans_eq (by ring)

theorem rotated_moment :
    ((regularAction G).average h.smoothingLaw s.original - s.original).traceNorm ≤
      16 * s.value / radiusScale k X ^ 2 := by
  have qp := h.radius_exceeds
  have vp := s.value_positive small
  have le := distance_with_domination (smoothingCost_lower _) s.original_pos
    ((regularAction G).average_trace h.smoothingLaw s.original)
    (moment_dominated (conjugateLaw_dom s.conjugation) (jump s.vector))
  rw [s.original_trace,smoothingCost,add_sub_cancel_left] at le
  apply le.trans
  apply le_trans (b:=2 * (6 * s.value / radiusScale k X ^ 2) +
      2 * (2 / radiusScale k X ^ 4) * s.value)
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (s.rotation_distance small) (by norm_num)) _
  field_simp
  linarith only [one_le_pow₀ qp.le (n:=2)]

theorem smoothing (hl : 1 < l) :
    (s.smoothed hl - s.firstMoment hl).frobeniusNorm ≤ 6 * s.value / radiusScale k X := by
  have qp := h.radius_exceeds
  have vp := s.value_positive small
  have u := (regularAction G).double_distance hl s.step_symmetric h.smoothing_symmetry
    s.conjugation (smoothingCost_lower _) s.original
    ((frobeniusNorm_le_traceNorm _).trans (s.rotated_moment small))
  apply le_of_sq_le_sq _ (by positivity)
  apply u.trans
  rw [smoothingCost,add_sub_cancel_left]
  have le := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobeniusNorm_nonneg _) s.original_norm 2)
      (by positivity : 0 ≤ 2 / radiusScale k X ^ 4))
    (mul_le_mul_of_nonneg_left s.original_norm
      (by positivity : 0 ≤ 2 * (16 * s.value / radiusScale k X ^ 2)))
  apply le.trans
  field_simp
  linarith only [one_le_pow₀ qp.le (n:=2)]

end BabaiDiameter.LogLog.Window.Run.Selected

namespace BabaiDiameter.LogLog.Window
open Matrix Real
namespace Run.Selected
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m) (hl : 1 < l)

theorem smoothed_auxiliary :
    (regularAction G).actionEnergy h.letters (s.smoothed hl) ≤
      4 * s.value ^ 2 / radiusScale k X ^ 196 := by
  have reg := h.reg
  have le : 2 ≤ smoothingScale k X := by
    rw [smoothingScale_eq]
    exact reg.scale_two.trans (le_self_pow₀ h.radius_exceeds.le (by decide))
  rw [← smoothingScale_eq]
  exact (regularAction G).resolvent_bound h.letters reg.smooth_large le (s.first_norm hl)

theorem smoothed_step (large : 2 ≤ l) :
    (regularAction G).actionEnergy s.stepLaw (s.smoothed hl) ≤ 8 * s.value ^ 2 / l := by
  have reg := h.reg
  apply ((regularAction G).actionEnergy_average s.stepLaw h.smoothing_symmetry
    s.conjugation (s.firstMoment hl)).trans
  have le := (regularAction G).resolvent_bound s.stepLaw hl large s.original_norm
  have b := mul_le_mul (smoothingCost_upper reg.scale_two) le
    ((regularAction G).actionEnergy_nonneg _ _) (by norm_num)
  exact b.trans_eq (by ring)

end Run.Selected
end BabaiDiameter.LogLog.Window

/-! Fixing the common cut at an arbitrary allowed scale. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Matrix Real
open scoped ComplexOrder
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m}

structure Cut (s : h.Selected i j m) (l : ℝ) : Prop where
  lower : radiusScale k X ^ 20 ≤ l
  upper : l ≤ radiusScale k X ^ 30
  small : selectionError k ≤ 1/100

namespace Cut
variable (c : Cut s l)

include c in
theorem two : 2 ≤ l :=
  (h.reg.scale_two.trans
    (le_self_pow₀ h.radius_exceeds.le (by decide : 20 ≠ 0))).trans c.lower

include c in
theorem large : 1 < l := lt_of_lt_of_le (by norm_num) c.two

noncomputable def first := s.firstMoment c.large
noncomputable def second := s.smoothed c.large

theorem first_positive : c.first.PosSemidef := s.first_pos _
theorem second_positive : c.second.PosSemidef := s.smoothed_pos _
theorem second_trace : c.second.trace.re = s.value := s.smoothed_trace _

theorem threshold :
    ∃ t : ℝ, 2*s.value/r ≤ t ∧ t ≤ 3*s.value/r ∧
      ∀ x, s.value / X^6 ≤ |c.second_positive.isHermitian.eigenvalues x - t| :=
  spectral_threshold h.reg c.second_positive c.second_trace (s.value_positive c.small)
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
  have xp := h.reg.positive
  have vp := s.value_positive c.small
  have qp := h.radius_exceeds
  apply le_of_mul_le_mul_left _ (show 0 < s.value / X^6 by positivity)
  apply ((cut_distance c.second_positive.isHermitian c.first_positive.isHermitian
    (by positivity) c.separated).trans (s.smoothing c.small c.large)).trans_eq
  field_simp

theorem complement :
    ((1-c.E₀) * c.first * (1-c.E₀)).opNorm ≤ 3*s.value/r :=
  (cut_complement c.first_positive
    (le_trans (by have := s.value_nonneg; positivity) c.level_low)).trans c.level_high

theorem mass_le : hs c.first c.E₀ ≤ hs s.original c.E₀ :=
  cut_mass (regularAction G) s.stepLaw c.large c.first_positive.isHermitian c.level

end Cut
end BabaiDiameter.LogLog.Window

namespace BabaiDiameter.LogLog.Window
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Cut
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

theorem auxiliary_energy :
    (regularAction G).actionEnergy h.letters c.E ≤ 4 * X^12 / radiusScale k X ^ 196 := by
  have xp := h.reg.positive
  have vp := s.value_positive c.small
  have p : 0 < s.value / X^6 := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  exact (((regularAction G).energy_cut c.second_positive.isHermitian p.le c.separated _).trans
    (s.smoothed_auxiliary c.large)).trans_eq (by field_simp)

theorem step_energy :
    (regularAction G).actionEnergy s.stepLaw c.E ≤ 8 * X^12 / l := by
  have xp := h.reg.positive
  have vp := s.value_positive c.small
  have p : 0 < s.value / X^6 := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  exact (((regularAction G).energy_cut c.second_positive.isHermitian p.le c.separated _).trans
    (s.smoothed_step c.large c.two)).trans_eq (by field_simp)

theorem letter_speed {x : G} (hx : x ∈ A) : (regularAction G).speed c.E x ≤ cutError k X := by
  have reg := h.reg
  have xp := reg.positive
  have qp := h.radius_exceeds
  have cp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have le := c.auxiliary_energy
  rw [UnitaryAction.actionEnergy,Run.letters,ex_unifOn,div_le_iff₀ cp] at le
  apply le_of_sq_le_sq _ reg.error_positive.le
  apply le_trans _ reg.error_square
  apply (single_le_sum (f:=fun y => (regularAction G).speed c.E y ^ 2)
    (fun y _ => sq_nonneg _) hx).trans
  apply le.trans
  apply (mul_le_mul_of_nonneg_left h.small (by positivity : 0 ≤ 4*X^12/radiusScale k X ^ 196)).trans_eq
  ring

theorem leak {x : G} (hx : x ∈ S ∪ A) :
    (regularAction G).leak c.E x ≤ 1 / radiusScale k X ^ 6 := by
  have reg := h.reg
  refine le_trans ((regularAction G).leak_word c.E (Nat.cast_nonneg _)
    reg.error_positive.le ?_ (Finset.union_subset h.cover (Vtlean.NonVN.subset_ball (by exact_mod_cast (show 1 ≤ ⌈4*X⌉₊ from Nat.ceil_pos.mpr (by have := reg.positive; positivity)))) hx)) reg.leak_allowance
  intro a ha
  have le := c.letter_speed ha
  rw [UnitaryAction.speed_comm] at le
  rw [UnitaryAction.leak,← opNorm_eq_norm]
  exact (opNorm_le_frobeniusNorm _).trans le

theorem admissible (ne : c.E ≠ 0) :
    (regularAction G).AdmissibleProjection (S ∪ A) (radiusScale k X) r c.E :=
  ⟨c.projection,ne,c.rank,fun _ hx => c.leak hx⟩

theorem witness_motion :
    (regularAction G).motion c.E (h.witness i) ≤ 2 / radiusScale k X := by
  by_cases eq : c.E = 0
  · rw [eq,UnitaryAction.motion,UnitaryAction.defect,Matrix.mul_zero,norm_zero]
    exact div_nonneg (by norm_num) (exp_pos _).le
  exact (h.witness_spec s.depth.le).2.2 c.E (c.admissible eq)

end Cut
end BabaiDiameter.LogLog.Window
