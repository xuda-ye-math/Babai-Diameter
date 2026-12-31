import BabaiDiameter.LogLog.WindowPaths
import BabaiDiameter.LogLog.WindowResolvent
import BabaiDiameter.Walk.Comparison

/-! The short-displacement event and a common constrained minimum. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
variable {k X R : ℝ} {j : ℕ}
noncomputable def middle (X : ℝ) (j : ℕ) := width X j - 1/(2*X^2)

theorem middle_gap (X : ℝ) (j : ℕ) :
    middle X j = width X (j+1) + 1/(2*X^2) := by
  rw [middle,width_succ]
  ring

namespace Run
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {S A : Finset G} {v z : G → ℝ} {r i m : ℕ}
  (h : Run k X S v R A r)
include h
theorem middle_bounds (hj : j ≤ rows X) :
    0 ≤ width X (j+1) ∧ width X (j+1) ≤ middle X j ∧ middle X j ≤ 1/4 := by
  have xp := h.reg.positive
  exact ⟨(h.usable (Nat.succ_le_succ hj)).2.2.1,
    by rw [middle_gap]; exact le_add_of_nonneg_right (by positivity),
    (sub_le_self _ (by positivity : 0 ≤ 1/(2*X^2))).trans
      (h.usable (hj.trans (Nat.le_succ _))).2.2.2⟩

theorem shifted_mem (hz : z ∈ centers v (middle X j)) {d : G}
    (hd : displacement v d ≤ 1/(4*X^2)) : shiftCenter v z d ∈ centers v (width X j) := by
  have xp := h.reg.positive
  have le := mul_le_mul_of_nonneg_left h.near (by positivity : 0 ≤ 1/(2*X^2))
  change l2Norm z ≤ _ at hz
  unfold middle at hz
  apply (shiftCenter_norm v z d).trans
  rw [show 1/(4*X^2) = 1/(2*X^2)*(1/2) by ring] at hd
  linarith only [hz,hd,le]

theorem short_smooth :
    h.smoothLaw.pr (fun d => ¬ displacement v d ≤ 1/(4*X^2)) ≤ selectionError k := by
  classical
  have xp := h.reg.positive
  have bound : h.smoothLaw.pr (fun d => ¬ displacement v d ≤ 1/(4*X^2)) *
      (1/(4*X^2))^2 ≤ stepEnergy h.smoothLaw v := by
    rw [Law.pr_eq,← Law.ex_mul_const]
    apply Law.ex_mono
    intro d
    split
    · rename_i bad
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (not_le.mp bad).le _
    · rw [zero_mul]
      exact sq_nonneg _
  have u := bound.trans (geometric_moment h.letters h.reg.walkScale_large h.symmetry v)
  apply le_trans _ h.reg.inverse_le_error
  have d : X^5 * (walkScale k X * stepEnergy h.letters v) ≤ 1/100 := by
    rw [← mul_assoc]
    exact h.mean
  have a := (mul_le_mul_of_nonneg_left u (pow_nonneg xp.le 5)).trans d
  rw [← mul_assoc, mul_right_comm, show X^5 * (1/(4*X^2))^2 = X/16 by field_simp; norm_num] at a
  rw [le_div_iff₀ xp]
  linarith only [a]

namespace Selected
variable {h} (s : h.Selected i j m)

noncomputable def objective (z : G → ℝ) := stepEnergy s.stepLaw (v+z)
noncomputable def auxSum (z : G → ℝ) :=
  stepEnergy s.components.first (v+z) + stepEnergy s.components.second (v+z) +
    stepEnergy s.components.third (v+z) + stepEnergy s.components.fourth (v+z)

theorem objective_eq (z : G → ℝ) :
    stepWeight k X m * s.objective z =
      stepEnergy s.components.main (v+z) + weight m * stepEnergy s.components.other (v+z) +
        minorWeight k X * s.auxSum z := s.step_ex _

theorem auxSum_nonneg (z : G → ℝ) : 0 ≤ s.auxSum z :=
  add_nonneg (add_nonneg (add_nonneg (stepEnergy_nonneg _ _) (stepEnergy_nonneg _ _))
    (stepEnergy_nonneg _ _)) (stepEnergy_nonneg _ _)

theorem shifted_pair (z : G → ℝ) :
    stepEnergy s.components.main (v+z) + weight m * stepEnergy s.components.other (v+z) =
      h.smoothLaw.ex (fun d =>
        s.plusLaw.ex (quadratic v (h.witness (i+1)) (shiftCenter v z d)) +
        weight m * s.minusLaw.ex (quadratic v (h.witness i) (shiftCenter v z d))) := by
  simp only [components,stepEnergy_orbit,principal,secondary,ex_convolve,quadratic_shift,
    Law.ex_add,Law.ex_const_mul]

include s

theorem pair_positive : 0 < h.pair i j m :=
  h.pair_pos s.depth (s.cap.le.trans (Nat.le_succ _))

theorem next_positive : 0 < h.pair i (j+1) m :=
  h.pair_pos s.depth (Nat.succ_le_succ s.cap.le)

theorem lower (hz : z ∈ centers v (middle X j)) :
    (1-selectionError k) * h.pair i j m ≤ stepWeight k X m * s.objective z := by
  rw [s.objective_eq,s.shifted_pair]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (minorWeight_pos _ _).le (s.auxSum_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h.short_smooth 1) s.pair_positive.le)
  exact lower_on_event _ (fun d => displacement v d ≤ 1/(4*X^2))
    (fun d => add_nonneg (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
      (mul_nonneg (weight_pos _).le (Law.ex_nonneg _ _ fun _ => sq_nonneg _)))
    (fun d hd => s.saddle (h.shifted_mem hz hd))

end Selected
end Run
end BabaiDiameter.LogLog.Window

/-! Upper bounds at a minimizer of the tighter capped energy. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Run.Selected
open Real
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

noncomputable def trial : G → ℝ := s.minimum.choose

theorem trial_mem : s.trial ∈ centers v (width X (j+1)) := s.minimum.choose_spec.1

theorem trial_middle : s.trial ∈ centers v (middle X j) :=
  centers_mono (h.middle_bounds s.cap.le).2.1 s.trial_mem

noncomputable def major := energy v h.reference (h.witness (i+1)) (Window.cap X R (j+1)) s.trial
noncomputable def minor := energy v h.reference (h.witness i) (Window.cap X R (j+1)) s.trial

theorem cost_eq : s.major + weight m * s.minor = h.pair i (j+1) m := s.minimum.choose_spec.2

include s in
theorem cap_nonneg : 0 ≤ Window.cap X R (j+1) :=
  (sq_nonneg _).trans (h.usable (Nat.succ_le_succ s.cap.le)).1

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
  have reg := h.reg
  apply (mul_le_mul (reg.minorWeight_error s.weight_index.le) s.trial_aux
    (s.auxSum_nonneg _) (mul_nonneg reg.error_pos.le (weight_pos _).le)).trans
  linarith only [mul_le_mul_of_nonneg_left s.minor_le reg.error_pos.le]

theorem trial_bound : stepWeight k X m * s.objective s.trial ≤
    (1 + 4 * selectionError k) * h.pair i (j+1) m := by
  rw [s.objective_eq]
  linarith only [s.trial_main,mul_le_mul_of_nonneg_left s.trial_other (weight_pos m).le,
    s.trial_light,s.cost_eq]

theorem trial_remainder :
    weight m * stepEnergy s.components.other (v+s.trial) + minorWeight k X * s.auxSum s.trial ≤
      6 * selectionError k * h.pair i (j+1) m := by
  have gain : weight m * s.minor ≤ 2 * selectionError k * h.pair i (j+1) m :=
    s.negligible s.trial_mem s.minimum.choose_spec.2
  linarith only [gain,mul_le_mul_of_nonneg_left s.trial_other (weight_pos m).le,s.trial_light]

include s in
theorem next_bound (small : selectionError k ≤ 1/2) :
    h.pair i (j+1) m ≤ (1+2*selectionError k) * h.pair i j m :=
  s.compare.1.trans (mul_le_mul_of_nonneg_right (h.reg.exp_error small) s.pair_positive.le)

theorem upper (small : selectionError k ≤ 1/2) :
    stepWeight k X m * s.objective s.trial ≤ (1+10*selectionError k) * h.pair i j m := by
  have ep := h.reg.error_pos
  apply (s.trial_bound.trans (mul_le_mul_of_nonneg_left (s.next_bound small) (by positivity))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ s.pair_positive.le
  linarith only [mul_le_mul_of_nonneg_left small ep.le]

end BabaiDiameter.LogLog.Window.Run.Selected
