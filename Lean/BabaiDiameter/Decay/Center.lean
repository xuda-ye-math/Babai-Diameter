import BabaiDiameter.Decay.Small

/-! The middle position incurs an extra intersection of the incoming spaces. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)}
  {y : Port → H} (U W : Submodule K V)

theorem middle_twist (ρ : H →* (V ≃ₗ[K] V)) (y g : Port → H) :
    dim (moved ρ (y middle) ⊓ combine ρ (front y g) middle U W) ≤
      dim (moved ρ (y middle) ⊓ act ρ (g middle)⁻¹
        (act ρ (g first) (act ρ (y first)⁻¹ U) ⊔ act ρ (g last) W)) +
      dim (act ρ (g first) (act ρ (y first)⁻¹ U) ⊓ act ρ (g last) W) := by
  let L := act ρ (g first) (act ρ (y first)⁻¹ U)
  let R := act ρ (g last) W
  have h := twist ρ (y middle) (act ρ (g middle)⁻¹ L) (act ρ (g middle)⁻¹ R)
  rw [← act_sup,← act_inf,dim_act] at h
  simp only [combine,left,right,middle_left,middle_right,act_mul]
  exact h

variable {μ : Law H} (pos : 0 < (finrank K V:ℝ)) (s : Spread ρ μ)
include pos s

theorem center (tiny : Tiny ρ (y middle)) (smallU : dim U ≤ finrank K V/256) :
    (triple μ).ex (fun g => dim (moved ρ (y middle) ⊓ combine ρ (front y g) middle U W)) ≤
      (dim U + dim W)/64 := by
  apply ((triple μ).ex_mono (middle_twist U W ρ y)).trans
  rw [Law.ex_add]
  have eq : (dim U + dim W)/64 = (dim U+dim W)/128 + (dim U+dim W)/128 := by ring
  rw [eq]
  apply add_le_add
  · apply resample μ middle
    intro g
    simp only [Function.update_self,Function.update_of_ne (show first ≠ middle by decide),
      Function.update_of_ne (show last ≠ middle by decide)]
    apply shifted pos s tiny
    exact (dim_sup_le _ _).trans_eq (by rw [dim_act,dim_act,dim_act])
  · apply resample μ first
    intro g
    simp only [Function.update_self,Function.update_of_ne (show last ≠ first by decide)]
    have d : dim (act ρ (y first)⁻¹ U) ≤ finrank K V/256 := by rwa [dim_act]
    apply (small pos s d _).trans
    rw [dim_act]
    linarith only [dim_nn U]


end BabaiDiameter.Decay
