import BabaiDiameter.Mixing.Dual

/-! Passing to annihilators preserves the additive intersection error exactly. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]

theorem dual_inter (ρ : H →* (V ≃ₗ[K] V)) (g : H) (U W : Submodule K (Dual K V)) :
    dim (act (dual ρ) g U ⊓ W) =
      dim (act ρ g U.dualCoannihilator ⊓ W.dualCoannihilator) +
        dim U + dim W - (finrank K V:ℝ) := by
  have a := perp (act (dual ρ) g U ⊔ W)
  rw [dualCoannihilator_sup_eq,transport] at a
  have b := modular (act (dual ρ) g U) W
  rw [dim_act] at b
  linarith only [a,b]

theorem Spread.dual {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H} (s : Spread ρ μ) :
    Spread (Mixing.dual ρ) μ := by
  intro U W
  have h := s U.dualCoannihilator W.dualCoannihilator
  rw [eq_sub_of_add_eq' (perp U),eq_sub_of_add_eq' (perp W)] at h
  simp only [dual_dim,dual_inter,μ.ex_sub,μ.ex_add,μ.ex_const]
  linarith only [h]


end BabaiDiameter.Mixing
