import BabaiDiameter.Walk.Accuracy

/-! Translating a center by an inverse regular action absorbs a common left
convolution in both terms of the pair. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {k X R : ℝ} {v z : G → ℝ} {j : ℕ}

noncomputable def stepEnergy (μ : Law G) (w : G → ℝ) :=
  μ.ex fun g => displacement w g ^ 2

theorem stepEnergy_nonneg (μ : Law G) (w : G → ℝ) : 0 ≤ stepEnergy μ w :=
  μ.ex_nonneg _ fun _ => sq_nonneg _

theorem stepEnergy_orbit (μ : Law G) (x : G) (v z : G → ℝ) :
    stepEnergy (signedOrbit μ x) (v+z) = μ.ex (quadratic v x z) :=
  signedOrbit_even μ x (fun g => displacement (v+z) g ^ 2)
    (fun g => congrArg (· ^ 2) (displacement_inv _ g))

theorem stepEnergy_cap {μ ν : Law G} {b : ℝ} (hb : 0 ≤ b)
    (hd : Dominated μ ν (exp b)) (x : G) (v z : G → ℝ) :
    stepEnergy (signedOrbit μ x) (v+z) ≤ energy v ν x b z := by
  rw [stepEnergy_orbit]
  exact le_cappedMax hb hd _

noncomputable def shiftCenter (v z : G → ℝ) (d : G) : G → ℝ :=
  (v+z) ∘ Equiv.mulLeft d - v

theorem shiftCenter_norm (v z : G → ℝ) (d : G) :
    l2Norm (shiftCenter v z d) ≤ l2Norm z + displacement v d := by
  rw [← displacement_inv v d]
  have eq : shiftCenter v z d = z ∘ Equiv.mulLeft d +
      (fun x => v ((d⁻¹)⁻¹*x) - v x) := by
    funext x
    simp [shiftCenter]
    ring
  rw [eq]
  exact (l2Norm_add_le _ _).trans_eq (by rw [l2Norm_comp_equiv]; rfl)

theorem quadratic_shift (v z : G → ℝ) (x d g : G) :
    quadratic v x z (d*g) = quadratic v x (shiftCenter v z d) g := by
  have eq : v + shiftCenter v z d = (v+z) ∘ Equiv.mulLeft d := add_sub_cancel _ _
  unfold quadratic displacement
  rw [eq,← l2Norm_comp_equiv (fun y => (v+z) (((d*g)*x*(d*g)⁻¹)⁻¹ * y) - (v+z) y)
    (Equiv.mulLeft d)]
  simp [Function.comp_def,mul_assoc]

end BabaiDiameter
