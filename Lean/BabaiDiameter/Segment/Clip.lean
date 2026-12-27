import BabaiDiameter.Radial.Fourth
import BabaiDiameter.Radial.Directional

/-! Truncation, orthogonal compression, and the effect of centering on errors. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix Real
variable {I α : Type*} [Fintype I] (μ : Law α) (f g : α → I → ℂ) {B : ℝ}

noncomputable def clip (B : ℝ) (f : α → I → ℂ) (x : α) :=
  if B < l2Norm (f x) then 0 else f x

theorem clip_bound (bp : 0 ≤ B) (x : α) : l2Norm (clip B f x) ≤ B := by
  unfold clip
  split
  · rwa [l2Norm_zero]
  · exact le_of_not_gt ‹_›

theorem clip_loss (B : ℝ) :
    energy μ (fun x => f x - clip B f x) =
      μ.ex (fun x => if B < l2Norm (f x) then l2Norm (f x)^2 else 0) := by
  apply μ.ex_congr
  intro x
  dsimp only
  unfold clip
  split <;> simp

theorem clip_test (B : ℝ) (P : Matrix I I ℂ) :
    energy μ (fun x => P *ᵥ clip B f x) ≤ energy μ (fun x => P *ᵥ f x) := by
  apply μ.ex_mono
  intro x
  dsimp only
  unfold clip
  split
  · simp only [mulVec_zero,l2Norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _
  · exact le_rfl

theorem clip_fourth (bp : 0 ≤ B) :
    B^2 * energy μ (fun x => f x - clip B f x) ≤ μ.ex (fun x => l2Norm (f x)^4) := by
  rw [clip_loss,← Law.ex_const_mul]
  apply μ.ex_mono
  intro x
  split
  · next hx =>
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp hx.le 2) (sq_nonneg _))
    exact (le_of_eq (by ring))
  · rw [mul_zero]
    positivity

theorem energy_diff (g h : α → I → ℂ) :
    energy μ (fun x => f x - h x) ≤
      2*energy μ (fun x => f x - g x) + 2*energy μ (fun x => g x - h x) := by
  unfold energy
  rw [← Law.ex_const_mul,← Law.ex_const_mul,← Law.ex_add]
  apply μ.ex_mono
  intro x
  dsimp only
  rw [← sub_add_sub_cancel (f x) (g x) (h x)]
  linarith only [l2Norm_add_sq_le (f x - g x) (g x - h x)]

theorem energy_near :
    energy μ f ≤ 5/4 * energy μ g + 5 * energy μ (fun x => f x - g x) := by
  unfold energy
  rw [← Law.ex_const_mul,← Law.ex_const_mul,← Law.ex_add]
  apply μ.ex_mono
  intro x
  have le : l2Norm (f x) ≤ l2Norm (g x) + l2Norm (f x-g x) := by
    rw [add_comm]; simpa only [sub_add_cancel] using l2Norm_add_le (f x-g x) (g x)
  linarith only [pow_le_pow_left₀ (l2Norm_nonneg _) le 2,
    sq_nonneg (l2Norm (g x)-4*l2Norm (f x-g x))]

variable [Fintype α]

theorem centered_loss :
    energy μ (fun x => centered μ f x - centered μ g x) ≤
      energy μ (fun x => f x - g x) := by
  rw [← centered_sub]
  exact energy_centered_le _ _

theorem uncentered_loss (hf : mean μ f = 0) :
    energy μ (fun x => f x - centered μ g x) ≤ energy μ (fun x => f x - g x) := by
  have h : centered μ f = f := by funext x; rw [centered,hf,sub_zero]
  simpa only [h] using centered_loss μ f g

end BabaiDiameter.Radial
