import BabaiDiameter.Linear.Deviation

/-! A reducible action stabilizes a nonzero proper subspace. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

def Stable (ρ : H →* (V ≃ₗ[K] V)) (U : Submodule K V) : Prop :=
  ∀ x, U.map (ρ x).toLinearMap = U

theorem proper (red : ¬ Irreducible ρ) :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ U ≠ ⊤ ∧ Stable ρ U := by
  unfold OrbitSize.Irreducible at red
  push Not at red
  obtain ⟨v,nv,small⟩ := red
  let U := span K (Set.range fun x => ρ x v)
  have mem : ∀ x : H, ρ x v ∈ U := fun x => subset_span (Set.mem_range_self _)
  refine ⟨U,?_,small,?_⟩
  · intro eq
    have m := mem 1
    rw [eq,map_one] at m
    exact nv m
  intro x
  have inv : ∀ y : H, U ≤ U.comap (ρ y).toLinearMap := by
    intro y
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    change ρ y (ρ a v) ∈ U
    simpa only [map_mul,mul_apply_eq_comp] using mem (y*a)
  refine le_antisymm (map_le_iff_le_comap.mpr (inv x)) ?_
  intro w hw
  exact ⟨ρ x⁻¹ w,inv x⁻¹ hw,reverse ρ x w⟩

end BabaiDiameter.Constituent
