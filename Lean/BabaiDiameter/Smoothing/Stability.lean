import BabaiDiameter.Smoothing.Rotation

/-! Stability of the original moment in trace norm and of the first
geometric average in Hilbert-Schmidt norm. -/
set_option autoImplicit false
namespace BabaiDiameter.FailedWindow.Selected
open Matrix Real
open scoped ComplexOrder
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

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

variable [IsSimpleGroup G] (small : selectionError k ≤ 1/100)
include small

theorem rotation_distance :
    ((regularAction G).average h.smoothingLaw s.original -
      jumpMoment (conjugateLaw h.smoothingLaw s.stepLaw) s.vector).traceNorm ≤
        6 * s.value / radiusScale k X ^ 2 := by
  have qp := h.critical.radius_exceeds
  have vp := s.value_positive small
  have le := smoothingCost_upper h.critical.regime.scale_two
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
  have qp := h.critical.radius_exceeds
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
  have qp := h.critical.radius_exceeds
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

end BabaiDiameter.FailedWindow.Selected
