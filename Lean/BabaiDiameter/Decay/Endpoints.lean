import BabaiDiameter.Decay.Small

/-! The two end positions reduce to one intersection with an independently moved space. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}
  (pos : 0 < (finrank K V:ℝ)) (s : Spread ρ μ)
  {y : Port → H} (U W : Submodule K V)
include pos s

theorem start (tiny : Tiny ρ (y first)) :
    (triple μ).ex (fun g => dim (moved ρ (y first) ⊓ combine ρ (front y g) first U W)) ≤
      (dim U + dim W)/128 := by
  apply resample μ first
  intro g
  let D := act ρ (g middle) U ⊔ act ρ (letter y g middle * g last) W
  have le : dim D ≤ dim U + dim W := by
    unfold D
    exact (dim_sup_le _ _).trans_eq (by rw [dim_act,dim_act])
  apply le_trans _ (shifted pos s tiny le)
  apply le_of_eq
  apply μ.ex_congr
  intro x
  simp only [combine,left,right,first_left,first_right,Function.update_self,Function.update_of_ne
    (show middle ≠ first by decide),Function.update_of_ne (show last ≠ first by decide)]
  have h : letter y (Function.update g first x) middle = letter y g middle := by
    simp [letter]
  rw [h,← cancel ρ (y first) (act ρ x⁻¹ D)]
  simp only [D,act_sup,act_mul]

theorem finish (tiny : Tiny ρ (y last)) :
    (triple μ).ex (fun g => dim (moved ρ (y last) ⊓ combine ρ (front y g) last U W)) ≤
      (dim U + dim W)/128 := by
  apply resample μ last
  intro g
  let D := act ρ ((letter y g middle)⁻¹ * g first * (y first)⁻¹) U ⊔
    act ρ (g middle * (y middle)⁻¹) W
  have le : dim D ≤ dim U + dim W := by
    unfold D
    exact (dim_sup_le _ _).trans_eq (by rw [dim_act,dim_act])
  apply le_trans _ (shifted pos s tiny le)
  apply le_of_eq
  apply μ.ex_congr
  intro x
  simp only [combine,left,right,last_left,last_right,Function.update_self,Function.update_of_ne
    (show middle ≠ last by decide),Function.update_of_ne (show first ≠ last by decide)]
  have h : letter y (Function.update g last x) middle = letter y g middle := by simp [letter]
  rw [h]
  simp only [D,act_sup,act_mul]


end BabaiDiameter.Decay
