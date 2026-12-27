import BabaiDiameter.Walk.Center

/-! Quadratic variation under a change of center. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Real
variable {G : Type*} [Group G] [Fintype G]

noncomputable def rotateVector (g : G) (v : G → ℝ) : G → ℝ := v ∘ Equiv.mulLeft g⁻¹
noncomputable def increment (v : G → ℝ) (g : G) : G → ℝ := rotateVector g v - v
noncomputable def bias (μ : Law G) (v : G → ℝ) : G → ℝ := fun x => μ.ex (fun g => increment v g x)

theorem increment_norm (v : G → ℝ) (g : G) : l2Norm (increment v g) = displacement v g := rfl

theorem rotate_norm (g : G) (v : G → ℝ) : l2Norm (rotateVector g v) = l2Norm v :=
  l2Norm_comp_equiv v _

theorem rotate_dot (g : G) (v w : G → ℝ) :
    rotateVector g v ⬝ᵥ w = v ⬝ᵥ rotateVector g⁻¹ w := by
  apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
  intro x
  simp [rotateVector]

omit [Fintype G] in
theorem rotate_mul (g h : G) (v : G → ℝ) :
    rotateVector (g*h) v = rotateVector g (rotateVector h v) := by
  funext x
  simp [rotateVector,mul_assoc]

omit [Fintype G] in
theorem rotate_one (v : G → ℝ) : rotateVector 1 v = v := by
  funext x
  simp [rotateVector]

omit [Fintype G] in
theorem increment_add (v w : G → ℝ) (g : G) :
    increment (v+w) g = increment v g + increment w g := by
  funext x
  simp [increment,rotateVector]
  ring

omit [Fintype G] in
theorem increment_sub (v w : G → ℝ) (g : G) :
    increment (v-w) g = increment v g - increment w g := by
  funext x
  simp [increment,rotateVector]
  ring

omit [Fintype G] in
theorem increment_product (v : G → ℝ) (g h : G) :
    increment v (g*h) = increment v g + rotateVector g (increment v h) := by
  rw [increment,rotate_mul]
  funext x
  simp [increment,rotateVector]

theorem increment_dot (v w : G → ℝ) (g : G) :
    increment v g ⬝ᵥ increment w g = - (increment v g⁻¹ ⬝ᵥ w) - increment v g ⬝ᵥ w := by
  have eq : rotateVector g⁻¹ (increment v g) = -increment v g⁻¹ := by
    funext x
    simp [increment,rotateVector]
  conv_lhs =>
    arg 2
    rw [increment]
  rw [dotProduct_sub]
  have tr := rotate_dot g⁻¹ (increment v g) w
  rw [inv_inv,eq,neg_dotProduct] at tr
  rw [← tr]

theorem bias_dot (μ : Law G) (v w : G → ℝ) :
    bias μ v ⬝ᵥ w = μ.ex fun g => increment v g ⬝ᵥ w := by
  unfold dotProduct
  rw [Law.ex_sum]
  simp only [bias,Law.ex_mul_const]

theorem energy_change {μ : Law G} (hs : SymmetricLaw μ) (v u : G → ℝ) :
    stepEnergy μ (v+u) = stepEnergy μ v - 4 * (bias μ v ⬝ᵥ u) + stepEnergy μ u := by
  have sym := hs.ex_inv (fun g => increment v g ⬝ᵥ u)
  simp only [stepEnergy,← increment_norm,increment_add,l2Norm_add_sq_real,
    increment_dot,Law.ex_add,Law.ex_const_mul,Law.ex_sub,Law.ex_neg,sym,bias_dot]
  ring

theorem energy_smul (μ : Law G) (v : G → ℝ) (a : ℝ) :
    stepEnergy μ (a • v) = a^2 * stepEnergy μ v := by
  simp only [stepEnergy,displacement_smul,mul_pow,sq_abs,Law.ex_const_mul]

theorem energy_continuous (μ : Law G) (v : G → ℝ) :
    Continuous (fun z => stepEnergy μ (v+z)) := by
  simp only [stepEnergy,Law.ex_eq_sum_mass,displacement,l2Norm_sq_real,Pi.add_apply]
  fun_prop

end BabaiDiameter
