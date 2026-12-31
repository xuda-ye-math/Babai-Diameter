import BabaiDiameter.HS.Action
import BabaiDiameter.HS.Mix

/-! Local unitary actions on rectangular vectors. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix HS Moments
variable {G I J : Type*} [Group G] [Fintype I] [Fintype J] [DecidableEq I]
  {Ω : Finset G} {ε : ℝ} {M : G → Matrix I I ℂ}
  {γ : Matrix I J ℂ} {x y : G}

noncomputable def translated (M : G → Matrix I I ℂ) (σ : Law G) (γ : Matrix I J ℂ) :=
  mix σ (fun a => M a * γ)

namespace LocalModel
variable (h : LocalModel Ω ε M)
include h

theorem act (hx : x ∈ Ω) (A : Matrix I J ℂ) :
    (M x*A).frobeniusNorm = A.frobeniusNorm := isometry (h.unitary _ hx) _

theorem act_diff (hx : x ∈ Ω) (A B : Matrix I J ℂ) :
    (M x*A - M x*B).frobeniusNorm = (A-B).frobeniusNorm := by
  rw [← Matrix.mul_sub,h.act hx]

theorem act_error (hx : x ∈ Ω) (hy : y ∈ Ω) (hp : x*y ∈ Ω)
    (a : γ.frobeniusNorm ≤ 1) :
    (M (x*y)*γ - M x*(M y*γ)).frobeniusNorm ≤ ε := by
  rw [← Matrix.mul_assoc]
  exact op_delta (h.approx _ hx _ hy hp) a

theorem translate_unit [Fintype G] {σ : Law G} (sub : σ.support ⊆ Ω)
    (a : γ.frobeniusNorm = 1) :
    (translated M σ γ).frobeniusNorm = 1 :=
  mix_unit _ _ (fun _ hx => (h.act (sub hx) _).trans a)

end LocalModel
end BabaiDiameter
