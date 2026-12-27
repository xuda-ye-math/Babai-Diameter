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

theorem translated_mul [Fintype G] [Fintype J] (U : Matrix I I ℂ) :
    (U * translated M σ γ).frobeniusNorm^2 =
      σ.ex (fun k => (U * (M k*γ)).frobeniusNorm^2) := by
  rw [translated,mul_mix,mix_sq]

theorem translated_sub (A B : Matrix I J ℂ) :
    translated M σ (A-B) = translated M σ A - translated M σ B := by
  simp only [translated,Matrix.mul_sub,mix_sub]

theorem translated_smul (a : ℝ) :
    translated M σ (a • γ) = a • translated M σ γ := by
  simp only [translated,Matrix.mul_smul,mix_smul]

variable [Group G] [Fintype G] [Fintype J] [DecidableEq I] {Ω : Finset G} {ε : ℝ}

theorem LocalModel.translate_coeff (h : LocalModel Ω ε M) (a : γ.frobeniusNorm = 1)
    (hx : x ∈ Ω) (sub : σ.support ⊆ Ω)
    (prod : ∀ k ∈ σ.support, k⁻¹*x ∈ Ω ∧ k⁻¹*x*k ∈ Ω) :
    ‖coefficient M (translated M σ γ * (translated M σ γ)ᴴ) x -
      cx σ (fun k => coefficient M (γ*γᴴ) (k⁻¹*x*k))‖ ≤ 2*ε := by
  rw [translated_pair]
  exact cx_delta σ fun k hk =>
    h.act_conjugate (sub hk) hx (prod k hk).1 (prod k hk).2 a

end BabaiDiameter
