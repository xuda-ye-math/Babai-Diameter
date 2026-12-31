import BabaiDiameter.HS.Translate
import BabaiDiameter.HS.Moment

/-! Local multiplication errors tested only against matrices
of bounded operator norm and unit Hilbert–Schmidt norm. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {Ω : Finset G} {ε b : ℝ}

structure Model (Ω : Finset G) (ε b : ℝ) (M : G → Matrix I I ℂ) : Prop where
  laws : LocalModel Ω 3 M
  act_error : ∀ {x y : G} {v : Matrix I I ℂ}, x ∈ Ω → y ∈ Ω → x*y ∈ Ω →
    v.frobeniusNorm ≤ 1 → v.opNorm^2 ≤ b →
      (M (x*y)*v - M x*(M y*v)).frobeniusNorm ≤ ε

namespace Model
variable (h : Model Ω ε b M) {x y : G} {v : Matrix I I ℂ}

theorem of_local {δ : ℝ} (a : LocalModel Ω δ M) (le : δ ≤ ε) (small : δ ≤ 3) :
    Model Ω ε b M :=
  ⟨a.restrict (Finset.Subset.refl _) a.one a.inv small,fun hx hy hp u _ => (a.act_error hx hy hp u).trans le⟩

include h

theorem act_pair (hx : x ∈ Ω) (hy : y ∈ Ω) (hd : x⁻¹*y ∈ Ω)
    (a : v.frobeniusNorm = 1) (small : v.opNorm^2 ≤ b) :
    ‖pair (M x*v) (M y*v) - coefficient M (v*vᴴ) (x⁻¹*y)‖ ≤ ε := by
  rw [state_pair,pair_adj,← pair_sub,← h.laws.adjoint _ hx]
  apply (pair_le _ _).trans
  rw [a,one_mul,frobeniusNorm_sub_comm]
  exact h.act_error (h.laws.inv _ hx) hy hd a.le small

end Model
end BabaiDiameter.LogLog.Screen
