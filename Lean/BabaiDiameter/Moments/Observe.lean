import BabaiDiameter.Moments.Flux

/-! Two bounds for a single tested pair and its conditional second moment. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
namespace Design
variable {α β I : Type*} [Fintype I] (μ : Law α) (v : α → I → ℂ) (ρ : Law β)
  (f : β → α → ℂ) {ν : Law (I → ℂ)} {τ δ : ℝ} (h : Design ν)

theorem weight_pos (w : I → ℂ) (ht : 0 ≤ τ) (s : Draw I) : 0 < weight w τ s := by
  unfold weight
  positivity

include h

theorem flux_weight_upper {w : I → ℂ} (hw : l2Norm w = 1) (tp : 0 ≤ τ) :
    ((ν.prod ν).ex fun s => flux μ v ρ f s * weight w τ s) ≤
      (1+2*τ)*(ν.prod ν).ex (flux μ v ρ f) := by
  unfold weight
  rw [h.flux_mass,flux_weight μ v ρ f ν (fun g => 1+τ*‖g ⬝ᵥ w‖^2)]
  exact h.weight_mean _ _ hw tp

theorem flux_observe (tp : 0 ≤ τ)
    (large : (4-2*δ)*((ν.prod ν).ex (flux μ v ρ f))^2 <
      (ν.prod ν).ex (fun s => flux μ v ρ f s^2)) :
    ∃ w, l2Norm w = 1 ∧
      τ*(2-δ-6*τ)*(ν.prod ν).ex (flux μ v ρ f) ≤
        (ν.prod ν).ex (fun s => flux μ v ρ f s * log (weight w τ s)) := by
  rw [h.flux_mass] at large ⊢
  obtain ⟨w,hw,cap⟩ := h.observe (ν.prod ρ) (leftVec μ v f) (δ:=δ)
    (by linarith only [large,h.flux_second μ v ρ f])
  refine ⟨w,hw,?_⟩
  unfold weight
  rw [flux_weight μ v ρ f ν (fun g => log (1+τ*‖g ⬝ᵥ w‖^2))]
  exact h.test_mean _ _ hw tp cap.le

end Design
end BabaiDiameter.Moments
