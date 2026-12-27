import BabaiDiameter.Walk.Reversal

/-! Inversion symmetrization and the effect of an extra random conjugator. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset
variable {G : Type*} [Group G] [Fintype G] {c : ℝ}

theorem SymmetricLaw.ex_inv {μ : Law G} (h : SymmetricLaw μ) (f : G → ℝ) :
    (μ.ex fun g => f g⁻¹) = μ.ex f := by
  simp only [Law.ex_eq_sum_mass]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp [h g])

noncomputable def symmetrize (μ : Law G) : Law G :=
  Law.ofMass (fun g => (μ.mass g + μ.mass g⁻¹) / 2)
    (fun _ => div_nonneg (add_nonneg (μ.mass_nonneg _) (μ.mass_nonneg _)) (by norm_num))
    (by
      have eq : ∑ g, μ.mass g⁻¹ = ∑ g, μ.mass g :=
        Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
      rw [← sum_div,sum_add_distrib,eq,Law.sum_mass]
      norm_num)

theorem symmetrize_ex (μ : Law G) (f : G → ℝ) :
    (symmetrize μ).ex f = μ.ex (fun g => (f g + f g⁻¹) / 2) := by
  simp only [symmetrize,Law.ex_eq_sum_mass,Law.mass_ofMass,div_mul_eq_mul_div,mul_div_assoc',
    ← sum_div,add_mul,mul_add,sum_add_distrib]
  have eq : ∑ g, μ.mass g⁻¹ * f g = ∑ g, μ.mass g * f g⁻¹ :=
    Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => by simp)
  rw [eq]

theorem symmetrize_symmetric (μ : Law G) : SymmetricLaw (symmetrize μ) := by
  intro g
  simp only [symmetrize,Law.mass_ofMass,inv_inv,add_comm]

noncomputable def signedOrbit (μ : Law G) (x : G) : Law G :=
  symmetrize (μ.map fun g => g*x*g⁻¹)

theorem signedOrbit_ex (μ : Law G) (x : G) (f : G → ℝ) :
    (signedOrbit μ x).ex f = μ.ex (fun g => (f (g*x*g⁻¹) + f (g*x*g⁻¹)⁻¹) / 2) := by
  rw [signedOrbit,symmetrize_ex,Law.ex_map]

theorem signedOrbit_even (μ : Law G) (x : G) (f : G → ℝ) (he : ∀ g, f g⁻¹ = f g) :
    (signedOrbit μ x).ex f = μ.ex (fun g => f (g*x*g⁻¹)) := by
  rw [signedOrbit_ex]
  exact μ.ex_congr fun g => by rw [he]; ring

omit [Fintype G] in
def ConjugationBound (δ μ : Law G) (c : ℝ) : Prop :=
  ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → (δ.ex fun d => μ.ex (fun x => f (d*x*d⁻¹))) ≤ c * μ.ex f

omit [Fintype G] in
theorem ConjugationBound.domination {δ μ : Law G} (h : ConjugationBound δ μ c) :
    Dominated (δ.bind fun d => μ.map (fun x => d*x*d⁻¹)) μ c := by
  classical
  intro x
  simp only [Law.mass,Law.pr_eq,Law.ex_bind,Law.ex_map]
  exact h (fun y => if y = x then 1 else 0) (by intro y; split <;> norm_num)

theorem signedOrbit_bound {δ μ : Law G} (h : Dominated (convolve δ μ) μ c) (x : G) :
    ConjugationBound δ (signedOrbit μ x) c := by
  intro f nf
  let φ := fun g : G => (f (g*x*g⁻¹) + f (g*x*g⁻¹)⁻¹) / 2
  have u := h.ex (f:=φ) (fun _ => div_nonneg (add_nonneg (nf _) (nf _)) (by norm_num))
  rw [ex_convolve] at u
  simp only [signedOrbit_ex]
  apply le_trans _ u
  apply le_of_eq
  exact δ.ex_congr fun d => μ.ex_congr fun g => by simp [φ,mul_assoc]

theorem signedOrbit_smooth {δ ν : Law G} (h : Dominated (convolve δ ν) ν c)
    (ρ : Law G) (x : G) :
    ConjugationBound δ (signedOrbit (convolve ν ρ) x) c := by
  apply signedOrbit_bound
  rw [← convolve_assoc]
  exact h.convolve_right _

end BabaiDiameter
