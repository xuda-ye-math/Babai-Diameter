import BabaiDiameter.Walk.Remainder

/-! The final walk has small energy in its tail. Any event of small probability
also has small energy under the principal conjugator law. -/
set_option autoImplicit false
namespace BabaiDiameter.FailedWindow.Selected
open Real
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)
  (small : selectionError k ≤ 1/100)
include small

theorem trial_excess :
    excess s.stepLaw (v+s.trial) (2*h.pair i (j+1) m) ≤ 25 * selectionError k * s.value := by
  let f := fun g => max (displacement (v+s.trial) g^2 - 2*h.pair i (j+1) m) 0
  have le : s.remainder f ≤ 24 * selectionError k * s.value := by
    apply le_trans _ (s.trial_rest small)
    exact s.remainder_mono fun g => max_le
      (sub_le_self _ (mul_nonneg (by norm_num) s.next_positive.le)) (sq_nonneg _)
  have main : s.components.main.ex f ≤ selectionError k * s.value := s.main_small small
  change s.stepLaw.ex f ≤ _
  apply (le_mul_of_one_le_left (s.stepLaw.ex_nonneg f (fun _ => le_max_right _ _))
    (stepWeight_min k X m)).trans
  unfold remainder at le
  linarith only [main,le]

theorem excess_bound :
    excess s.stepLaw s.vector (16*s.value) ≤ 116 * selectionError k * s.value := by
  apply le_trans (excess_change s.stepLaw s.vector (v+s.trial)
    (b:=2*h.pair i (j+1) m) (by linarith only [s.next_upper small]))
  rw [show v+s.trial - s.vector = s.trial-s.center by unfold vector; abel]
  linarith only [s.trial_excess small,s.change small]

theorem tails :
    (s.stepLaw.ex fun y => if 10*√s.value < displacement s.vector y then
      displacement s.vector y ^ 2 else 0) ≤ 232 * selectionError k * s.value :=
  (tail_energy _ _ s.value_nonneg).trans
    (by linarith only [s.excess_bound small])

theorem main_excess :
    excess s.components.main s.vector (16*s.value) ≤ 250 * selectionError k * s.value := by
  have le : excess s.components.main s.vector (16*s.value) ≤
      stepWeight k X m * excess s.stepLaw s.vector (16*s.value) :=
    (s.step_component _ (fun _ => le_max_right _ _)).1
  have reg := h.critical.regime
  have nn : 0 ≤ excess s.stepLaw s.vector (16*s.value) :=
    s.stepLaw.ex_nonneg _ (fun _ => le_max_right _ _)
  linarith only [le,mul_le_mul_of_nonneg_right (reg.stepWeight_upper s.weight_index.le) nn,
    s.excess_bound small,mul_nonneg reg.error_pos.le s.value_nonneg]

theorem principal_event (E : G → Prop) [DecidablePred E] :
    (s.principal.ex fun g => if E g then quadratic v (h.witness (i+1)) s.center g else 0) ≤
      (250 * selectionError k + 16 * s.principal.pr E) * s.value := by
  have le := s.main_excess small
  change excess (signedOrbit s.principal (h.witness (i+1))) (v+s.center) _ ≤ _ at le
  rw [excess_orbit] at le
  have up : (s.principal.ex fun g => if E g then quadratic v (h.witness (i+1)) s.center g else 0) ≤
      (s.principal.ex fun g => max (quadratic v (h.witness (i+1)) s.center g - 16*s.value) 0) +
      16*s.value * s.principal.pr E := by
    rw [Law.pr_eq,← Law.ex_const_mul,← Law.ex_add]
    apply Law.ex_mono
    intro g
    split
    · rw [mul_one]
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    rw [mul_zero,add_zero]
    exact le_max_right _ _
  linarith only [le,up]

end BabaiDiameter.FailedWindow.Selected
