import BabaiDiameter.Walk.Minimizer
import BabaiDiameter.Walk.Trial

/-! A single constrained minimum working at all subsequent walk lengths. -/
set_option autoImplicit false
namespace BabaiDiameter.FailedWindow.Selected
open Real Matrix
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

include s in
theorem middle_pos : 1/8 ≤ middleRadius X j :=
  (h.critical.regime.grid_center_bounds (Nat.succ_le_succ s.cap.le)).1.trans
    (h.critical.regime.middle_bounds s.cap.le).2.1

noncomputable def center : G → ℝ :=
  (ballMinimum_exists s.stepLaw v ((by norm_num : (0:ℝ) ≤ 1/8).trans s.middle_pos)).choose

noncomputable def vector := v+s.center
noncomputable def value := s.objective s.center

theorem optimum : BallMinimum s.stepLaw v (middleRadius X j) s.center :=
  (ballMinimum_exists s.stepLaw v ((by norm_num : (0:ℝ) ≤ 1/8).trans s.middle_pos)).choose_spec

theorem center_small : l2Norm s.center ≤ l2Norm v / 4 := by
  have le := (h.critical.regime.middle_bounds s.cap.le).2.2
  exact le_trans s.optimum.mem
    ((mul_le_mul_of_nonneg_right le (l2Norm_nonneg v)).trans_eq (by ring))

theorem minimize : s.value ≤ s.objective s.trial := s.optimum.minimal _ s.trial_middle

theorem value_nonneg : 0 ≤ s.value := stepEnergy_nonneg _ _

variable [IsSimpleGroup G] (small : selectionError k ≤ 1/100)
include small

theorem value_lower : h.pair i j m / 3 ≤ s.value := by
  have le : (1-selectionError k) * h.pair i j m ≤ stepWeight k X m * s.value :=
    s.lower s.optimum.mem
  linarith only [le,s.pair_positive,
    mul_le_mul_of_nonneg_right small s.pair_positive.le,
    mul_le_mul_of_nonneg_right (h.critical.regime.stepWeight_upper s.weight_index.le) s.value_nonneg]

theorem value_positive : 0 < s.value :=
  (div_pos s.pair_positive (by norm_num)).trans_le (s.value_lower small)

theorem trial_upper : s.objective s.trial ≤ 2 * h.pair i j m := by
  have le : 0 ≤ s.objective s.trial := s.value_nonneg.trans s.minimize
  apply (le_mul_of_one_le_left le (stepWeight_min k X m)).trans
  exact (s.upper (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith) s.pair_positive.le)

theorem value_upper : s.value ≤ 2 * h.pair i j m :=
  s.minimize.trans (s.trial_upper small)

theorem next_upper : h.pair i (j+1) m ≤ 4 * s.value := by
  apply (s.next_bound (by linarith)).trans
  linarith only [s.value_lower small,mul_le_mul_of_nonneg_right small s.pair_positive.le,
    s.pair_positive]

theorem gap : s.objective s.trial - s.value ≤ 33 * selectionError k * s.value := by
  have le : (1-selectionError k) * h.pair i j m ≤ stepWeight k X m * s.value :=
    s.lower s.optimum.mem
  apply (le_mul_of_one_le_left (sub_nonneg.mpr s.minimize) (stepWeight_min k X m)).trans
  linarith only [s.upper (by linarith),le,mul_le_mul_of_nonneg_left
    (s.value_lower small) h.critical.regime.error_pos.le]

theorem change : stepEnergy s.stepLaw (s.trial-s.center) ≤ 33 * selectionError k * s.value :=
  (s.optimum.cost_change s.step_symmetric s.trial_middle).trans (s.gap small)

theorem relative_gap : s.objective s.trial - s.value ≤ s.value :=
  (s.gap small).trans (mul_le_of_le_one_left s.value_nonneg (by linarith))

theorem value_scale : s.value ≤ 2 * upperEnergy k X R :=
  (s.value_upper small).trans (mul_le_mul_of_nonneg_left
    (h.pair_bounds s.depth (s.cap.le.trans (Nat.le_succ _))).2 (by norm_num))

end BabaiDiameter.FailedWindow.Selected
