import BabaiDiameter.Constituent.Image
import BabaiDiameter.Assembly.Covers

/-! Passing from an irreducible action to a bounded or dense central covering group. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

open Assembly
open Real (log log_nonneg)
variable [Fintype G] [IsSimpleGroup G] [Fintype K] [FiniteDimensional K V]

theorem realize (na : ¬ IsMulCommutative G) (onto : Function.Surjective π)
    (cen : π.ker ≤ Subgroup.center H) (le : ρ.ker ≤ π.ker)
    (irr : OrbitSize.Irreducible ρ) {x : H} (nx : π x ≠ 1)
    (small : Natural.weight ρ x ≤ 100)
    (order : 2*(finrank K V:ℝ)^2*log (Fintype.card K) ≤ 5*log (Nat.card G)) :
    Covered G := by
  obtain ⟨p,eq,sur,cent⟩ := factor onto cen le
  let a := ρ.range.subtype
  have inj : Function.Injective a := ρ.range.subtype_injective
  by_cases lo : finrank K V ≤ LowDegree.limit
  · have nv : Nontrivial V := by
      obtain ⟨v,hv⟩ := delta_ne ρ (x:=x) (fun h =>
        nx (MonoidHom.mem_ker.mp (le (MonoidHom.mem_ker.mpr h))))
      exact ⟨_,_,hv⟩
    have pos : 0 < finrank K V := Module.finrank_pos
    right
    refine ⟨ρ.range,K,Fin (finrank K V),inferInstance,inferInstance,inferInstance,
      inferInstance,⟨⟨0,pos⟩⟩,p,matrices a,?_,sur,cent,?_⟩
    · rwa [Fintype.card_fin]
    · rw [(matrices a).ker_eq_bot_iff.mpr (injective_matrices inj)]
      exact bot_le
  have high : 10^12 ≤ (finrank K V:ℝ) := by
    exact_mod_cast (le_trans (by decide : 10^12 ≤ LowDegree.limit) (le_of_not_ge lo))
  left
  refine ⟨ρ.range,K,V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,p,a,⟨⟨sur,LowDegree.center na sur cent,inj,
      irreducible_range irr,high,?_,?_⟩,order⟩⟩
  · rw [Nat.card_eq_fintype_card] at order
    have pos : 0 ≤ log (Fintype.card G) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    linarith only [order,pos]
  · refine ⟨ρ.rangeRestrict x,by rwa [eq],?_⟩
    change Natural.weight ρ x ≤ _
    linarith only [high,small]

end BabaiDiameter.Constituent
