import BabaiDiameter.Orbit.Uncondition

/-! The translated moment theorem for any diffuse law on the permitted ball. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Estimate
open Matrix Real HS
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t : ℝ} {μ σ : Law G}
  (e : Estimate T M γ t)
include e

theorem plain_corr {a : ℝ} (ap : 0 ≤ a) (fit : a+1 ≤ R)
    (sub : μ.support ⊆ V.sets a) (atom : Diffuse μ s.small) :
    corr μ (fun y => M y*γ) (4*s.n) ≤ ((1+s.ζ)*t)^(4*s.n) := by
  have h := e.fixed_corr (shift_of_radius ap (le_refl 0)
    (by linarith : a+0+1 ≤ R) sub (V.one (le_refl 0))) atom
  simpa only [e.model.identity,Matrix.one_mul] using h

theorem fixed_mean {k : G} (d : Shift T μ k) (atom : Diffuse μ s.small) :
    (avg μ M * (M k*γ)).frobeniusNorm^2 ≤ (1+s.ζ)*t := by
  rw [avg_mul]
  exact avg_le _ _ (by have := s.np; omega) (by have := e.pos; have := s.zp; positivity)
    (e.fixed_corr d atom)

variable [Fintype G]

theorem translated_corr (d : ∀ k ∈ σ.support, Shift T μ k) (atom : Diffuse μ s.small) :
    corr μ (fun y => M y * translated M σ γ) (4*s.n) ≤ ((1+s.ζ)*t)^(4*s.n) := by
  simp only [translated,mul_mix]
  exact corr_mix μ σ (fun k y => M y*(M k*γ)) (fun k hk => e.fixed_corr (d k hk) atom)

theorem translated_mean (d : ∀ k ∈ σ.support, Shift T μ k) (atom : Diffuse μ s.small) :
    (avg μ M * translated M σ γ).frobeniusNorm^2 ≤ (1+s.ζ)*t := by
  rw [translated_mul]
  exact σ.ex_le_const_support (fun k hk => e.fixed_mean (d k hk) atom)

end BabaiDiameter.Testing.Estimate
