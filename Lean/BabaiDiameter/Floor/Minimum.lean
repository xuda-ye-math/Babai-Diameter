import BabaiDiameter.Floor.Lower
import BabaiDiameter.Orbit.Translated

/-! The short test family retains a strictly positive minimum. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Tests
open Matrix Real HS
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} (T : Tests V s R)
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ}
  (h : LocalModel (V.sets R) s.ε M)
  (tight : ((V.sets 5).card:ℝ) ≤ exp (s.h+s.W*s.n))
  (lower : exp (1-s.W) ≤ minCoeff M (V.sets 2))
include h tight lower

theorem floor (unit : γ.frobeniusNorm = 1) :
    exp (-(2*s.W)) < maxCoeff M T.X (γ*γᴴ) := by
  by_contra! small
  have e : Estimate T M γ (exp (-(2*s.W))) := ⟨h,unit,s.floor_order,small⟩
  have bd := e.plain_corr (by norm_num : (0:ℝ) ≤ 5) (by linarith only [T.outer] : 5+1 ≤ R)
    (support_unifOn _ (five V)).subset
    ((T.toVolume.unif (by norm_num : (1:ℝ) ≤ 5) _).mono (s.full.trans s.diffuse))
  exact (not_lt_of_ge ((T.large_moment h unit tight lower).trans
    (mul_le_mul_of_nonneg_left bd (mul_nonneg s.τ_pos.le (sq_nonneg _))))) s.floor_lt

theorem floor_min :
    exp (-(2*s.W)) < minCoeff M T.X := by
  let : Nonempty I := h.dimension
  obtain ⟨ρ,hρ,eq,_⟩ := minCoeff_attained M T.X
  obtain ⟨γ,e⟩ := state_factor hρ
  rw [← eq,e]
  exact T.floor h tight lower (state_factor_norm hρ e)

theorem minimum :
    ∃ γ : Matrix I I ℂ, Estimate T M γ (minCoeff M T.X) ∧
      exp (-(2*s.W)) < minCoeff M T.X ∧ minCoeff M T.X ≤ minCoeff M (V.sets 2) := by
  let : Nonempty I := h.dimension
  obtain ⟨ρ,hρ,eq,_⟩ := minCoeff_attained M T.X
  obtain ⟨γ,e⟩ := state_factor hρ
  have ge := T.floor_min h tight lower
  refine ⟨γ,⟨h,state_factor_norm hρ e,s.floor_order.trans ge.le,by rw [← e,eq]⟩,
    ge,minCoeff_mono T.subset⟩

end BabaiDiameter.Testing.Tests
