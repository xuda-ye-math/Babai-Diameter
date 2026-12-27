import BabaiDiameter.Caps.Fraction
import BabaiDiameter.Orbit.Translated
import BabaiDiameter.Testing.Translate

/-! Quantitative cap parameters and witnesses on translated states. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real Finset Moments

structure Precision (s : Scale) (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/1000
  loss : s.ζ ≤ η^3/10^10
  big : 10000 ≤ η^2*s.n
  space : ∃ D : Finset ℂ, PhaseNet η D ∧ 2*s.n+log (D.card:ℝ) ≤ s.h/10

theorem Precision.le {s : Scale} {η : ℝ} (h : Precision s η) : s.ζ ≤ η := by
  have a := pow_le_pow_of_le_one h.pos.le (by linarith only [h.small] : η ≤ 1)
    (show 1 ≤ 3 by norm_num)
  rw [pow_one] at a
  linarith only [h.loss,a,h.pos]

variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ}

noncomputable def Tests.law (T : Tests V s R) := unifOn T.D T.d

def Witness (T : Tests V s R) (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (t p : ℝ) :=
  ∀ σ : Law G, σ.support ⊆ V.sets p →
    ∃ x ∈ T.X, (1-s.ζ)*t ≤ ‖cx T.law
      (fun g => coefficient M (translated M σ γ * (translated M σ γ)ᴴ) (g⁻¹*x*g))‖

end BabaiDiameter.Testing
