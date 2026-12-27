import BabaiDiameter.Second.Stable

/-! Expanding translated coefficients into averages over the multiplying group elements. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Moments
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R p q : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {σ ν : Law G}

omit [Fintype G] in
theorem convolve_sub (hp : 0 ≤ p) (hq : 0 ≤ q)
    (left : σ.support ⊆ V.sets p) (right : ν.support ⊆ V.sets q) :
    (convolve σ ν).support ⊆ V.sets (p+q) := by
  intro y hy
  obtain ⟨g,hg,hy⟩ := Law.mem_support_bind.mp hy
  obtain ⟨k,hk,rfl⟩ := Law.mem_support_map.mp hy
  exact V.mul hp hq (left hg) (right hk)

omit [Fintype G] in
theorem cx_convolve (σ τ : Law G) (f : G → ℂ) :
    cx (convolve σ τ) f = cx σ (fun u => cx τ (fun v => f (u*v))) := by
  simp only [convolve,cx_bind,cx_map]

omit [Group G] [DecidableEq I] in
theorem translate_form (A B : Matrix I I ℂ) :
    pair (A * translated M σ γ) (B * translated M σ γ) =
      cx σ (fun k => pair (A*(M k*γ)) (B*(M k*γ))) := by
  rw [translated,mul_mix,mul_mix,pair_mix]

omit [Group G] [DecidableEq I] in
theorem three_form (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (μ σ τ : Law G) (x : G) :
    let C := translated M μ (translated M σ (translated M τ γ))
    coefficient M (C*Cᴴ) x =
      cx μ (fun g => cx σ (fun u => cx τ (fun k =>
        pair (M g*(M u*(M k*γ))) (M x*(M g*(M u*(M k*γ))))))) := by
  simp only [translated_pair,← Matrix.mul_assoc,translate_form]

theorem initial (h1 : M 1 = 1) :
    scoreMax T M γ (Law.pure 1) = maxCoeff M T.X (γ*γᴴ) := by
  have eq (x : G) :
      coefficient M (translated M (Law.pure 1) γ * (translated M (Law.pure 1) γ)ᴴ) x =
        coefficient M (γ*γᴴ) x := by
    rw [translated_pair,cx_pure,h1,Matrix.one_mul,state_pair]
  simp only [scoreMax,maxCoeff,eq]

end BabaiDiameter.Testing
