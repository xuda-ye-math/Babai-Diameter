import BabaiDiameter.Decay.Uniform

/-! A subspace of dimension at most one part in 256 loses a small fraction in expectation. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}
  (pos : 0 < (finrank K V:ℝ)) (s : Spread ρ μ)
include pos s

theorem small {U : Submodule K V} (h : dim U ≤ finrank K V/256) (W : Submodule K V) :
    μ.ex (fun g => dim (act ρ g U ⊓ W)) ≤ dim W / 128 := by
  apply le_of_mul_le_mul_left _ pos
  linarith only [s.bound U W,mul_le_mul_of_nonneg_right h (dim_nn W)]

theorem shifted {x : H} (tiny : Tiny ρ x) {U W : Submodule K V}
    {D : Submodule K V} (le : dim D ≤ dim U + dim W) :
    μ.ex (fun g => dim (moved ρ x ⊓ act ρ g⁻¹ D)) ≤ (dim U + dim W)/128 := by
  have h : dim (moved ρ x) ≤ finrank K V/256 := by
    change weight ρ x ≤ _
    unfold Tiny at tiny
    linarith
  simp only [← exchange]
  exact (small pos s h D).trans (by gcongr)


end BabaiDiameter.Decay
