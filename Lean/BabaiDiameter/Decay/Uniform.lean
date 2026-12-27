import BabaiDiameter.Decay.Geometry

/-! Conditioning at one of the three incidences. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def triple (μ : Law H) : Law (Port → H) := Law.pi (fun _ => μ)

variable (μ : Law H)

theorem resample (i : Port) {f : (Port → H) → ℝ} {a : ℝ}
    (bound : ∀ g, μ.ex (fun x => f (Function.update g i x)) ≤ a) :
    (triple μ).ex f ≤ a := by
  rw [triple,Law.ex_pi_update _ i]
  exact Law.ex_le_const _ bound

theorem reverse_law :
    ((triple μ).map fun x => x ∘ rev) = triple μ :=
  Law.pi_map_comp (fun _ => μ) (show Function.Injective rev from
    Function.Involutive.injective rev_rev)

end BabaiDiameter.Decay
