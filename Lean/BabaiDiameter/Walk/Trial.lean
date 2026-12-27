import BabaiDiameter.Walk.Comparison

/-! Upper bounds at a minimizer of the tighter capped energy. -/
set_option autoImplicit false
namespace BabaiDiameter.FailedWindow.Selected
open Real
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

noncomputable def trial : G → ℝ := s.minimum.choose

theorem trial_mem : s.trial ∈ centers v (gridCenter X (j+1)) := s.minimum.choose_spec.1

theorem trial_middle : s.trial ∈ centers v (middleRadius X j) :=
  centers_mono (h.critical.regime.middle_bounds s.cap.le).2.1 s.trial_mem

noncomputable def major := energy v h.reference (h.witness (i+1)) (gridCap X (j+1)) s.trial
noncomputable def minor := energy v h.reference (h.witness i) (gridCap X (j+1)) s.trial

theorem cost_eq : s.major + weight m * s.minor = h.pair i (j+1) m := s.minimum.choose_spec.2

include s in
theorem cap_nonneg : 0 ≤ gridCap X (j+1) :=
  (sq_nonneg _).trans (h.critical.regime.usable_grid (Nat.succ_le_succ s.cap.le)).1

theorem major_nonneg : 0 ≤ s.major := energy_nonneg _ _ _ s.cap_nonneg _
theorem minor_nonneg : 0 ≤ s.minor := energy_nonneg _ _ _ s.cap_nonneg _

theorem major_le : s.major ≤ h.pair i (j+1) m :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (weight_pos m).le s.minor_nonneg)) s.cost_eq.le

theorem minor_le : weight m * s.minor ≤ h.pair i (j+1) m :=
  le_trans (le_add_of_nonneg_left s.major_nonneg) s.cost_eq.le

theorem trial_main : stepEnergy s.components.main (v+s.trial) ≤ s.major :=
  stepEnergy_cap s.cap_nonneg s.principal_next _ _ _

theorem trial_other : stepEnergy s.components.other (v+s.trial) ≤ s.minor :=
  stepEnergy_cap s.cap_nonneg s.secondary_next _ _ _

theorem trial_aux : s.auxSum s.trial ≤ 4 * s.minor := by
  have le : s.auxSum s.trial ≤ s.minor + s.minor + s.minor + s.minor :=
    add_le_add (add_le_add (add_le_add
      (stepEnergy_cap s.cap_nonneg s.principal_next _ _ _)
      (stepEnergy_cap s.cap_nonneg s.translated_next _ _ _))
      (stepEnergy_cap s.cap_nonneg s.primaryVisits_cap _ _ _))
      (stepEnergy_cap s.cap_nonneg s.translatedVisits_cap _ _ _)
  exact le.trans_eq (by ring)

theorem trial_light : minorWeight k X * s.auxSum s.trial ≤
    4 * selectionError k * h.pair i (j+1) m := by
  have reg := h.critical.regime
  apply (mul_le_mul (reg.minorWeight_error s.weight_index.le) s.trial_aux
    (s.auxSum_nonneg _) (mul_nonneg reg.error_pos.le (weight_pos _).le)).trans
  linarith only [mul_le_mul_of_nonneg_left s.minor_le reg.error_pos.le]

theorem trial_bound : stepWeight k X m * s.objective s.trial ≤
    (1 + 4 * selectionError k) * h.pair i (j+1) m := by
  rw [s.objective_eq]
  linarith only [s.trial_main,mul_le_mul_of_nonneg_left s.trial_other (weight_pos m).le,
    s.trial_light,s.cost_eq]

variable [IsSimpleGroup G]

theorem trial_remainder :
    weight m * stepEnergy s.components.other (v+s.trial) + minorWeight k X * s.auxSum s.trial ≤
      6 * selectionError k * h.pair i (j+1) m := by
  have gain : weight m * s.minor ≤ 2 * selectionError k * h.pair i (j+1) m :=
    s.negligible s.trial_mem s.minimum.choose_spec.2
  linarith only [gain,mul_le_mul_of_nonneg_left s.trial_other (weight_pos m).le,s.trial_light]

include s in
theorem next_bound (small : selectionError k ≤ 1/2) :
    h.pair i (j+1) m ≤ (1+2*selectionError k) * h.pair i j m :=
  s.compare.1.trans (mul_le_mul_of_nonneg_right (h.critical.regime.exp_error small) s.pair_positive.le)

theorem upper (small : selectionError k ≤ 1/2) :
    stepWeight k X m * s.objective s.trial ≤ (1+10*selectionError k) * h.pair i j m := by
  have ep := h.critical.regime.error_pos
  apply (s.trial_bound.trans (mul_le_mul_of_nonneg_left (s.next_bound small) (by positivity))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ s.pair_positive.le
  linarith only [mul_le_mul_of_nonneg_left small ep.le]

end BabaiDiameter.FailedWindow.Selected
