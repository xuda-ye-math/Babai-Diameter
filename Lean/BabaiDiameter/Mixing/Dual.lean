import BabaiDiameter.Mixing.Walk

/-! The contragredient action transports annihilators and preserves displacement rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

open Natural
variable (ρ : H →* (V ≃ₗ[K] V))

def dual : H →* (Dual K V ≃ₗ[K] Dual K V) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by rw [inv_one,map_one]; rfl
  map_mul' g h := by rw [mul_inv_rev,map_mul]; rfl

theorem dual_apply (g : H) (φ : Dual K V) (v : V) :
    dual ρ g φ v = φ (ρ g⁻¹ v) := rfl

theorem transport (g : H) (A : Submodule K (Dual K V)) :
    (act (dual ρ) g A).dualCoannihilator = act ρ g A.dualCoannihilator := by
  ext v
  rw [mem_dualCoannihilator]
  constructor
  · intro h
    refine ⟨ρ g⁻¹ v,(mem_dualCoannihilator _).mpr (fun φ hφ => ?_),reverse ρ g v⟩
    exact h (dual ρ g φ) ⟨φ,hφ,rfl⟩
  · rintro ⟨u,hu,rfl⟩ _ ⟨φ,hφ,rfl⟩
    change φ (ρ g⁻¹ (ρ g u)) = 0
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    exact (mem_dualCoannihilator _).mp hu φ hφ

variable [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem dual_weight (x : H) : weight (dual ρ) x = weight ρ x := by
  have eq : delta (dual ρ) x = (delta ρ x⁻¹).dualMap := by
    ext φ v
    change φ (ρ x⁻¹ v) - φ v = φ (ρ x⁻¹ v - v)
    rw [map_sub]
  rw [← weight_inv ρ x]
  unfold weight moved
  rw [eq,LinearMap.finrank_range_dualMap_eq_finrank_range]

theorem dual_dim : finrank K (Dual K V) = finrank K V := by
  exact Module.finrank_linearMap_self K K V

theorem perp (W : Submodule K (Dual K V)) :
    dim W + dim W.dualCoannihilator = finrank K V := by
  unfold dim
  exact_mod_cast Subspace.finrank_add_finrank_dualCoannihilator_eq W


end BabaiDiameter.Mixing
