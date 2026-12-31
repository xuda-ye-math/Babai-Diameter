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

end BabaiDiameter
