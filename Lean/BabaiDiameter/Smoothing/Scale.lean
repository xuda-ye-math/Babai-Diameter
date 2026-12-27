import BabaiDiameter.Smoothing.Regular
import BabaiDiameter.Walk.Tails

/-! Quantitative costs at the auxiliary smoothing scale. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {k X Q : ℝ}

noncomputable def smoothingScale (k X : ℝ) := exp (196 * (k*log X))

theorem smoothingScale_eq (k X : ℝ) : smoothingScale k X = radiusScale k X ^ 196 := by
  rw [smoothingScale,radiusScale,← exp_nat_mul,Nat.cast_ofNat]

noncomputable def smoothingCost (Q : ℝ) := 1+2/Q^4

theorem smoothingCost_lower (Q : ℝ) : 1 ≤ smoothingCost Q :=
  le_add_of_nonneg_right (by positivity)

theorem smoothingCost_upper (hq : 2 ≤ Q) : smoothingCost Q ≤ 2 := by
  have qp : 1 ≤ Q := by linarith
  have le := div_le_one_of_le₀ (hq.trans (le_self_pow₀ qp (by decide : 4 ≠ 0)))
    (by positivity)
  unfold smoothingCost
  linarith

namespace Regime
variable (reg : Regime k X)
include reg

theorem scale_two : 2 ≤ radiusScale k X := by linarith only [reg.scale_large]

theorem smooth_large : 1 < smoothingScale k X :=
  one_lt_exp_iff.mpr (mul_pos (by norm_num) reg.parameter_positive)

theorem smooth_lt : smoothingScale k X < walkScale k X := by
  rw [walkScale,smoothingScale,exp_lt_exp]
  linarith only [reg.parameter_positive]

theorem smooth_cost_le :
    (1 - smoothingScale k X / walkScale k X)⁻¹ ≤ smoothingCost (radiusScale k X) := by
  let Q := radiusScale k X
  have q2 : 2 ≤ Q := reg.scale_two
  have qp : 1 < Q := by linarith
  have le := q2.trans (le_self_pow₀ qp.le (by decide : 4 ≠ 0))
  have eq : smoothingScale k X / walkScale k X = 1/Q^4 := by
    rw [walkScale_eq,smoothingScale_eq]
    change Q^196/Q^200 = _
    field_simp
  rw [eq,smoothingCost]
  change (1-1/Q^4)⁻¹ ≤ 1+2/Q^4
  have pos : 0 < 1-1/Q^4 := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [inv_le_iff_one_le_mul₀ pos]
  field_simp
  linarith only [le]

end Regime

namespace FailedWindow
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ} (h : FailedWindow k X S v R A r)

noncomputable def smoothingLaw := geometric h.letters h.critical.regime.smooth_large

theorem smoothing_symmetry : SymmetricLaw h.smoothingLaw :=
  geometric_symmetric h.symmetry _

theorem smoothing_steps :
    h.smoothingLaw.ex (displacement v) ≤ smoothingScale k X * R ∧
      stepEnergy h.smoothingLaw v ≤ 2 * (smoothingScale k X * R)^2 := by
  refine geometric_displacement _ (zero_le_one.trans h.lower) v ?_
  intro s hs
  exact mem_dispBall.mp (h.aux.sub (by simpa only [letters,support_unifOn] using hs))

include h in
theorem smoothing_fit :
    smoothingScale k X * R * X^12 * radiusScale k X ^ 4 ≤ l2Norm v := by
  have qp := h.critical.radius_exceeds
  have rp := zero_lt_one.trans_le h.lower
  apply le_trans _ h.scale_margin
  rw [smoothingScale_eq,show radiusScale k X ^ 196 * R * X^12 * radiusScale k X ^ 4 =
    R * (radiusScale k X ^ 200 * X^12) by ring]
  apply mul_le_mul_of_nonneg_left _ rp.le
  apply le_trans (mul_le_mul_of_nonneg_left (h.critical.regime.dominates_fixed
    (show 12 ≤ 10^20 by norm_num)) (by positivity : 0 ≤ radiusScale k X ^ 200))
  rw [← pow_succ]
  exact pow_le_pow_right₀ qp.le (by decide)

include h in
theorem smoothing_short : smoothingScale k X * R ≤ l2Norm v := by
  have xp := h.critical.xpos
  have qp := h.critical.radius_exceeds
  have rp := zero_lt_one.trans_le h.lower
  have sp := zero_lt_one.trans h.critical.regime.smooth_large
  exact ((le_mul_of_one_le_right (by positivity : 0 ≤ smoothingScale k X * R)
    (one_le_pow₀ xp (n:=12))).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ qp.le (n:=4)))).trans h.smoothing_fit

theorem Selected.conjugation {h : FailedWindow k X S v R A r} (s : h.Selected i j m) :
    ConjugationBound h.smoothingLaw s.stepLaw (smoothingCost (radiusScale k X)) := by
  intro f nn
  have reg := h.critical.regime
  exact (s.step_conjugation reg.smooth_large reg.smooth_lt _ nn).trans
    (mul_le_mul_of_nonneg_right reg.smooth_cost_le (Law.ex_nonneg _ _ nn))

end FailedWindow
end BabaiDiameter
