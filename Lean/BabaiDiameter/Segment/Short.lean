import BabaiDiameter.Segment.Clip
import BabaiDiameter.Transfer.Mass

/-! Centered increments after removing the high-displacement tail. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Radial
variable {G : Type*} [Group G] [Fintype G]

theorem mean_jump (μ : Law G) (w : G → ℝ) :
    mean μ (jump w) = complexVector (bias μ w) := by
  funext x
  simp [mean,Finset.sum_apply,jump,complexVector,bias,Law.ex_eq_sum_mass,Complex.real_smul]

theorem energy_jump (μ : Law G) (w : G → ℝ) : Radial.energy μ (jump w) = stepEnergy μ w := by
  simp only [Radial.energy,jump_norm,stepEnergy]

omit [Fintype G] in
theorem jump_one (w : G → ℝ) : jump w 1 = 0 := by
  funext x
  simp [jump,complexVector,increment,rotateVector]

variable [DecidableEq G]

theorem mart_jump {α : Type*} (e : α → G) (w : G → ℝ) {n : ℕ} (x : Radial.Path α n) :
    mart e (regularAction G) (fun a => jump w (e a)) x = jump w (endpoint e x) := by
  induction n with
  | zero => simp only [mart,endpoint,jump_one]
  | succ n ih => rw [mart,ih,endpoint,jump_mul]

namespace FailedWindow.Selected
variable {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

noncomputable def uncut := centered s.stepLaw (jump s.vector)
noncomputable def short := centered s.stepLaw (clip (10*√s.value) (jump s.vector))

theorem short_zero : mean s.stepLaw s.short = 0 := mean_centered _ _
theorem uncut_zero : mean s.stepLaw s.uncut = 0 := mean_centered _ _

theorem short_bound (x : G) : l2Norm (s.short x) ≤ 20*√s.value :=
  (centered_bound _ _ (clip_bound _ (by positivity)) x).trans_eq (by ring)

theorem short_test (P : Matrix G G ℂ) :
    Radial.energy s.stepLaw (fun x => P *ᵥ s.short x) ≤
      Radial.energy s.stepLaw (fun x => P *ᵥ jump s.vector x) := by
  rw [short,mulVec_centered]
  exact (energy_centered_le _ _).trans (clip_test _ _ _ _)

theorem short_upper : Radial.energy s.stepLaw s.short ≤ s.value := by
  have t := s.short_test 1
  simp only [one_mulVec,energy_jump] at t
  exact t

variable [IsSimpleGroup G] (small : selectionError k ≤ 1/100)
include small

theorem short_error : Radial.energy s.stepLaw (fun x => s.uncut x - s.short x) ≤
    232 * selectionError k * s.value := by
  apply (centered_loss s.stepLaw (jump s.vector) (clip (10*√s.value) (jump s.vector))).trans
  simp only [clip_loss,jump_norm]
  exact s.tails small

end FailedWindow.Selected
end BabaiDiameter
