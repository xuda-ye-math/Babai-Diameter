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

theorem act_error' (hx : x ∈ Ω) (hy : y ∈ Ω) (hp : x*y ∈ Ω)
    (a : γ.frobeniusNorm ≤ 1) :
    (M x*(M y*γ) - M (x*y)*γ).frobeniusNorm ≤ ε := by
  rw [frobeniusNorm_sub_comm]
  exact h.act_error hx hy hp a

theorem act_pair (hx : x ∈ Ω) (hy : y ∈ Ω) (hd : x⁻¹*y ∈ Ω)
    (a : γ.frobeniusNorm = 1) :
    ‖pair (M x*γ) (M y*γ) - coefficient M (γ*γᴴ) (x⁻¹*y)‖ ≤ ε := by
  rw [pair_adj,← Matrix.mul_assoc,HS.pair,← state_factor_trace (γ := γ) rfl,coefficient]
  exact (state_trace_lipschitz (density a) _ _).trans (h.diff_approx hx hy hd)

theorem act_conjugate (hx : x ∈ Ω) (hy : y ∈ Ω) (hd : x⁻¹*y ∈ Ω)
    (hc : x⁻¹*y*x ∈ Ω) (a : γ.frobeniusNorm = 1) :
    ‖pair (M x*γ) (M y*(M x*γ)) - coefficient M (γ*γᴴ) (x⁻¹*y*x)‖ ≤ 2*ε := by
  rw [pair_adj,← Matrix.mul_assoc,← Matrix.mul_assoc,
    HS.pair,← state_factor_trace (γ := γ) rfl,coefficient]
  apply le_trans (state_trace_lipschitz (density a) _ _)
  apply le_trans (opNorm_sub_le_add_sub _ (M (x⁻¹*y)*M x) _)
  rw [← Matrix.sub_mul,opNorm_mul_unitary _ (h.unitary _ hx),opNorm_sub_comm (M (x⁻¹*y)*M x)]
  linarith only [h.diff_approx hx hy hd,h.approx _ hd _ hx hc]

theorem translate_unit [Fintype G] {σ : Law G} (sub : σ.support ⊆ Ω)
    (a : γ.frobeniusNorm = 1) :
    (translated M σ γ).frobeniusNorm = 1 :=
  mix_unit _ _ (fun _ hx => (h.act (sub hx) _).trans a)

end LocalModel
end BabaiDiameter
