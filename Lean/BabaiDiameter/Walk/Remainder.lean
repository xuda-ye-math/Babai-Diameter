import BabaiDiameter.Walk.Exception

/-! The non-principal part of the step measure, before normalization. -/
set_option autoImplicit false
namespace BabaiDiameter.FailedWindow.Selected
open Real
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

noncomputable def remainder (f : G → ℝ) :=
  stepWeight k X m * s.stepLaw.ex f - s.components.main.ex f

theorem remainder_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ s.remainder f :=
  sub_nonneg.mpr (s.step_component f hf).1

theorem remainder_mono {f g : G → ℝ} (le : ∀ x, f x ≤ g x) : s.remainder f ≤ s.remainder g := by
  have nn := s.remainder_nonneg (f:=fun x => g x - f x) (fun x => sub_nonneg.mpr (le x))
  simp only [remainder,Law.ex_sub] at nn ⊢
  linarith only [nn]

theorem remainder_le {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    s.remainder f ≤ stepWeight k X m * s.stepLaw.ex f :=
  sub_le_self _ (Law.ex_nonneg _ _ hf)

theorem remainder_add (f g : G → ℝ) :
    s.remainder (fun x => 2*(f x + g x)) = 2*(s.remainder f + s.remainder g) := by
  simp only [remainder,Law.ex_const_mul,Law.ex_add]
  ring

variable [IsSimpleGroup G] (small : selectionError k ≤ 1/100)
include small

theorem trial_rest :
    s.remainder (fun g => displacement (v+s.trial) g^2) ≤ 24 * selectionError k * s.value := by
  have eq : s.remainder (fun g => displacement (v+s.trial) g^2) =
      weight m * stepEnergy s.components.other (v+s.trial) + minorWeight k X * s.auxSum s.trial := by
    change stepWeight k X m * s.objective s.trial - stepEnergy s.components.main (v+s.trial) = _
    rw [s.objective_eq]
    ring
  rw [eq]
  linarith only [s.trial_remainder,
    mul_le_mul_of_nonneg_left (s.next_upper small) h.critical.regime.error_pos.le]

theorem rest :
    s.remainder (fun g => displacement s.vector g ^ 2) ≤ 200 * selectionError k * s.value := by
  have eq : v+s.trial - s.vector = s.trial-s.center := by unfold vector; abel
  apply (s.remainder_mono (displacement_change s.vector (v+s.trial))).trans
  rw [s.remainder_add,eq]
  have le : s.remainder (fun g => displacement (s.trial-s.center) g ^ 2) ≤
      stepWeight k X m * stepEnergy s.stepLaw (s.trial-s.center) :=
    s.remainder_le (fun _ => sq_nonneg _)
  have reg := h.critical.regime
  have high := reg.stepWeight_upper s.weight_index.le
  have nn := stepEnergy_nonneg s.stepLaw (s.trial-s.center)
  linarith only [s.trial_rest small,le,s.change small,mul_le_mul_of_nonneg_right high nn,
    mul_nonneg reg.error_pos.le s.value_nonneg]

theorem principal_energy :
    stepWeight k X m * s.value - 200 * selectionError k * s.value ≤
      stepEnergy s.components.main s.vector :=
  sub_le_comm.mp (s.rest small)

end BabaiDiameter.FailedWindow.Selected
