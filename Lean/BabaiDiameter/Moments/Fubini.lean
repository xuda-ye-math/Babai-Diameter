import BabaiDiameter.Moments.Complex

/-! Fubini identities for the second and third products of complex averages. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α β γ δ : Type*} (ν : Law β) (μ : Law α) (ρ : Law γ) (σ : Law δ)

theorem cx_lin (w : β → ℂ) (f : β → α → ℂ) :
    cx ν (fun t => w t * cx μ (f t)) =
      cx μ (fun i => cx ν (fun t => w t * f t i)) := by
  simp only [← cx_left]
  exact cx_comm _ _ _

theorem cx_bilin (w : β → ℂ) (f : β → α → ℂ) (g : β → γ → ℂ) :
    cx ν (fun t => w t * (cx μ (f t)*cx ρ (g t))) =
      cx μ (fun i => cx ρ (fun j => cx ν (fun t => w t * (f t i * g t j)))) := by
  have eq (t : β) : cx μ (f t) * cx ρ (g t) =
      cx μ (fun i => cx ρ (fun j => f t i * g t j)) := by
    simp only [cx_left,cx_right]
  simp only [eq]
  rw [cx_lin ν μ]
  exact cx_congr _ fun i => cx_lin ν ρ _ _

theorem cx_factor (f : β → α → ℂ) (g : β → γ → ℂ) :
    cx ν (fun t => cx μ (f t)*cx ρ (g t)) =
      cx μ (fun i => cx ρ (fun j => cx ν (fun t => f t i * g t j))) := by
  simpa only [one_mul] using cx_bilin ν μ ρ (fun _ => 1) f g

theorem cx_three (f : β → α → ℂ) (g : β → γ → ℂ) (h : β → δ → ℂ) :
    cx ν (fun t => cx μ (f t)*cx ρ (g t)*cx σ (h t)) =
      cx μ (fun i => cx ρ (fun j => cx σ (fun k =>
        cx ν (fun t => f t i * g t j * h t k)))) := by
  simp only [mul_assoc]
  have eq (t : β) : cx ρ (g t) * cx σ (h t) =
      cx ρ (fun j => cx σ (fun k => g t j * h t k)) := by
    simp only [cx_left,cx_right]
  simp only [eq]
  rw [cx_factor]
  apply cx_congr
  intro i
  apply cx_congr
  intro j
  exact cx_lin _ _ _ _

theorem cx_mass (f : β → α → ℂ) :
    ((ν.ex fun t => ‖cx μ (f t)‖^2):ℂ) =
      cx μ (fun i => cx μ (fun j => cx ν (fun t => conj (f t i) * f t j))) := by
  rw [← cx_square]
  simp only [← cx_conj]
  exact cx_factor _ _ _ _ _

theorem cx_mass_weight (w : β → ℝ) (f : β → α → ℂ) :
    ((ν.ex fun t => w t * ‖cx μ (f t)‖^2):ℂ) =
      cx μ (fun i => cx μ (fun j => cx ν (fun t => (w t:ℂ) * (conj (f t i) * f t j)))) := by
  rw [← cx_real]
  simp only [Complex.ofReal_mul,← norm_as_square,← cx_conj]
  exact cx_bilin _ _ _ _ _ _

theorem cx_triple_product (f : β → α → ℂ) :
    cx ν (fun t => conj (cx μ (fun i => (f t i)^2)) * (cx μ (f t))^2) =
      cx μ (fun i => cx μ (fun j => cx μ (fun k =>
        cx ν (fun t => conj (f t i)^2 * f t j * f t k)))) := by
  rw [show (fun t => conj (cx μ (fun i => (f t i)^2)) * (cx μ (f t))^2) =
      (fun t => cx μ (fun i => conj (f t i)^2) * cx μ (f t) * cx μ (f t)) by
        funext t
        simp only [← cx_conj,map_pow]; ring]
  exact cx_three _ _ _ _ _ _ _

end BabaiDiameter.Moments
