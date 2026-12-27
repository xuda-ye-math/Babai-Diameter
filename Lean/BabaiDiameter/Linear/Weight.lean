import BabaiDiameter.Linear.Deviation

/-! Rank bounds for low-rank commutators. -/
set_option autoImplicit false
namespace BabaiDiameter.Natural
open Module Submodule
open scoped commutatorElement
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  (ρ : H →* (V ≃ₗ[K] V))

theorem weight_inv (x : H) : weight ρ x⁻¹ = weight ρ x := by rw [weight,moved_inv,weight]

variable [FiniteDimensional K V]

theorem weight_conj (g x : H) : weight ρ (g*x*g⁻¹) = weight ρ x := by
  have le (u v : H) : weight ρ (u*v*u⁻¹) ≤ weight ρ v := by
    rw [weight,moved_conj,weight]
    exact Nat.cast_le.mpr (finrank_map_le _ _)
  exact le_antisymm (le _ _) (by simpa [mul_assoc] using le g⁻¹ (g*x*g⁻¹))

theorem weight_mul (x y : H) : weight ρ (x*y) ≤ weight ρ x + weight ρ y := by
  have a := finrank_mono (moved_mul ρ x y)
  have b := finrank_sup_add_finrank_inf_eq (moved ρ x) (moved ρ y)
  unfold weight
  exact_mod_cast a.trans ((Nat.le_add_right _ _).trans b.le)

theorem weight_comm (x y : H) : weight ρ ⁅x,y⁆ ≤ 2*weight ρ y := by
  rw [commutatorElement_def]
  exact (weight_mul _ _ _).trans_eq (by rw [weight_conj,weight_inv,two_mul])

omit [FiniteDimensional K V] in
theorem fixed {x : H} (low : weight ρ x < finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ρ x v = v := by
  by_contra! no
  have inj : Function.Injective (delta ρ x) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    by_contra nv
    exact no v nv (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
  rw [weight,moved,LinearMap.finrank_range_of_inj inj] at low
  exact lt_irrefl _ low

end BabaiDiameter.Natural
