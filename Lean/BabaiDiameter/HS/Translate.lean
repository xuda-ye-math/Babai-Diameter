import BabaiDiameter.HS.Local

/-! Coefficients of translated states and their averaged conjugates. -/
set_option autoImplicit false
namespace BabaiDiameter
open HS Matrix Moments
variable {G I J α : Type*} [Fintype I]
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {x : G} {σ : Law G}

theorem cx_delta (μ : Law α) {f g : α → ℂ} {δ : ℝ}
    (h : ∀ a ∈ μ.support, ‖f a - g a‖ ≤ δ) :
    ‖cx μ f - cx μ g‖ ≤ δ := by
  rw [← cx_sub]
  exact (cx_norm _ _).trans (μ.ex_le_const_support h)

theorem translated_pair [Fintype G] [Fintype J] :
    coefficient M (translated M σ γ * (translated M σ γ)ᴴ) x =
      cx σ (fun k => pair (M k*γ) (M x*(M k*γ))) := by
  rw [state_pair,translated,mul_mix,pair_mix]

end BabaiDiameter
