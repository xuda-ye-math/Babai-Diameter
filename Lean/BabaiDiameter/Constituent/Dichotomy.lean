import BabaiDiameter.LowDegree.Faithful

/-! Two normal subgroups with commuting intersection cannot both map onto a nonabelian simple group. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

open Subgroup
variable [IsSimpleGroup G] (na : ¬ IsMulCommutative G) (onto : Function.Surjective π)

include onto in
theorem image_top {M : Subgroup H} [h : M.Normal] (ne : ¬ M ≤ π.ker) :
    M.map π = ⊤ := by
  let := h.map π onto
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    (fun eq => ne ((M.map_eq_bot_iff).mp eq))

include na onto in
theorem dichotomy (M N : Subgroup H) [M.Normal] [N.Normal]
    (comm : ∀ x ∈ M ⊓ N, ∀ y ∈ M ⊓ N, π x * π y = π y * π x) :
    M ≤ π.ker ∨ N ≤ π.ker := by
  by_contra! bad
  have trivial : M ⊓ N ≤ π.ker := by
    by_contra nz
    have eq := image_top onto nz
    apply na
    apply isMulCommutative_iff.mpr
    intro a b
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (eq.ge (mem_top a))
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (eq.ge (mem_top b))
    exact comm x hx y hy
  have le := (commutator_le_inf M N).trans trivial
  have bot := (Subgroup.map_eq_bot_iff _).mpr le
  rw [map_commutator,image_top onto bad.1,image_top onto bad.2] at bot
  apply na
  apply isMulCommutative_iff.mpr
  intro a b
  exact (commutator_eq_bot_iff_le_centralizer.mp bot (mem_top b)) a (mem_top a)

end BabaiDiameter.Constituent
