import BabaiDiameter.LogLog.ScreenUncondition

/-! The translated moment theorem for any diffuse law on the permitted ball. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen.Estimate
open BabaiDiameter.Testing (Scale)
open Real Matrix HS
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I I ℂ} {t b : ℝ} {μ σ : Law G}
  (e : Estimate T M γ t b)
include e

theorem plain_corr {a : ℝ} (ap : 0 ≤ a) (fit : a+1 ≤ R)
    (sub : μ.support ⊆ V.sets a) (atom : Diffuse μ s.small) :
    corr μ (fun y => M y*γ) (4*s.n) ≤ ((1+s.ζ)*t)^(4*s.n) := by
  have h := e.fixed_corr (shift_of_radius ap (le_refl 0)
    (by linarith : a+0+1 ≤ R) sub (V.one (le_refl 0))) atom
  simpa only [e.model.laws.identity,Matrix.one_mul] using h

theorem fixed_mean {k : G} (d : Shift T μ k R) (atom : Diffuse μ s.small) :
    (avg μ M * (M k*γ)).frobeniusNorm^2 ≤ (1+s.ζ)*t := by
  rw [avg_mul]
  exact avg_le _ _ (by have := s.np; omega) (by have := e.pos; have := s.zp; positivity)
    (e.fixed_corr d atom)

end BabaiDiameter.LogLog.Screen.Estimate
