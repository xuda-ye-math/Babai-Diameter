import BabaiDiameter.Decay.Experiment

/-! The two incoming branches give a uniform recurrence for the expected dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

noncomputable def meanDim (ρ : H →* (V ≃ₗ[K] V)) (μ : Law H) (C : FieldAt b (Submodule K V))
    (f : Recipe b H) (l j : ℕ) (v : Vertex b) (i : Port) : ℝ :=
  (law b μ).ex fun g => dim (flag ρ C (build f g) l v i j)

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}
  {C : FieldAt b (Submodule K V)} {f : Recipe b H}

theorem recurrence (lim : ∀ v, Limited ρ μ (C v) (f v)) {l : ℕ} (le : l+1 ≤ b)
    (v : Vertex b) (i : Port) (j : ℕ) :
    meanDim ρ μ C f (l+1) (j+1) v i ≤
      meanDim ρ μ C f l (j+1) (cross v (left i)) (left i) +
      meanDim ρ μ C f l (j+1) (cross v (right i)) (right i) +
      (meanDim ρ μ C f l j (cross v (left i)) (left i) +
       meanDim ρ μ C f l j (cross v (right i)) (right i))/64 := by
  unfold meanDim
  simp only [flag_next]
  have a := (law b μ).ex_mono fun g =>
    dim_sup_le (incoming ρ (build f g v) (flag ρ C (build f g) l) v i (j+1))
      (C v i ⊓ incoming ρ (build f g v) (flag ρ C (build f g) l) v i j)
  rw [Law.ex_add] at a
  refine a.trans (add_le_add ?_ (local_bound lim le v i j))
  rw [← Law.ex_add]
  apply Law.ex_mono
  intro g
  exact dim_combine ρ _ _ _ _


end BabaiDiameter.Decay
