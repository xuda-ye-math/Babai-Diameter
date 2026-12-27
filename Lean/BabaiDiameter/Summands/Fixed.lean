import BabaiDiameter.Summands.Exponential

/-! A normal subgroup in an irreducible representation acts trivially or has no fixed vectors. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}
open Matrix UnitaryRep Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] {σ : UnitaryRep G I}
  {B : ι → Subgroup G} {x : ι → G}

theorem no_fixed [A.Normal] (irr : σ.IsIrreducible) {g : G} (m : g ∈ A) (ne : σ g ≠ 1) :
    FreeOfFixed σ.toRepresentation A := by
  let U := (σ.comp A.subtype).invariants
  have inv : σ.IsInvariant U := by
    intro y v hv a
    have t : (y⁻¹ * a.val * y) ∈ A :=
      Subgroup.Normal.conj_mem' inferInstance _ a.2 _
    have eq : σ (y⁻¹*a.val*y) *ᵥ v = v := hv ⟨_,t⟩
    change σ a.val *ᵥ σ y *ᵥ v = _
    rw [mulVec_mulVec,← map_mul,show a.val*y=y*(y⁻¹*a.val*y) by group,
      map_mul,← mulVec_mulVec,eq]
  rcases irr.eq_bot_or_eq_top U inv with h|h
  · intro v f
    have t : v ∈ U := fun a => f _ a.2
    rwa [h,Submodule.mem_bot] at t
  · exfalso
    apply ne
    apply Matrix.mulVec_injective
    funext v
    have t : v ∈ U := h.symm ▸ Submodule.mem_top
    rw [Matrix.one_mulVec]
    exact t ⟨g,m⟩

theorem count [∀ i, (B i).Normal] [∀ i, Group.IsPerfect (B i)]
    (irr : σ.IsIrreducible) (comm : ∀ i j, i ≠ j → ⁅B i,B j⁆ = ⊥)
    (mem : ∀ i, x i ∈ B i) (S : Finset ι) (active : ∀ i ∈ S, σ (x i) ≠ 1) :
    2^S.card ≤ Fintype.card I := by
  have := irr.nonempty
  have t := rank (W:=⊤) comm S (fun i h => no_fixed irr (mem i) (active i h))
    (by exact top_ne_bot) (fun _ _ _ _ _ _ => Submodule.mem_top)
  simpa using t

end BabaiDiameter.Summands
