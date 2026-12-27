import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite separating coordinates selected from the orbit of a single form. -/
set_option autoImplicit false
namespace BabaiDiameter.OrbitSize
open Module Submodule
variable {H K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem spanning [FiniteDimensional K V] (f : H → V) :
    ∃ m ≤ finrank K V, ∃ e : Fin m → H,
      span K (Set.range (f ∘ e)) = span K (Set.range f) := by
  classical
  obtain ⟨B,sub,eq,li⟩ := exists_linearIndependent K (Set.range f)
  let : Fintype B := @Fintype.ofFinite _ li.finite
  choose r hr using fun x : B => sub x.property
  let t := (Fintype.equivFin B).symm
  refine ⟨_,li.fintype_card_le_finrank,r ∘ t,?_⟩
  have same : Set.range (f ∘ (r ∘ t)) = B := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      simp only [Function.comp_apply,hr]
      exact (t i).property
    · intro hx
      obtain ⟨i,hi⟩ := t.surjective ⟨x,hx⟩
      exact ⟨i,by rw [Function.comp_apply,Function.comp_apply,hi,hr]⟩
  rw [same,eq]

variable [Group H]

def Irreducible (ρ : H →* (V ≃ₗ[K] V)) : Prop :=
  ∀ v : V, v ≠ 0 → span K (Set.range fun g => ρ g v) = ⊤

variable {ρ : H →* (V ≃ₗ[K] V)} (irr : Irreducible ρ)
include irr

theorem Irreducible.detect {v : V} (nv : v ≠ 0) {ψ : V →ₗ[K] K} (np : ψ ≠ 0) :
    ∃ g : H, ψ (ρ g v) ≠ 0 := by
  by_contra! no
  apply np
  refine LinearMap.ext_on (irr v nv) ?_
  rintro _ ⟨g,rfl⟩
  exact no g

theorem Irreducible.coordinates [FiniteDimensional K V] {ψ : V →ₗ[K] K} (np : ψ ≠ 0) :
    ∃ m ≤ finrank K V, ∃ e : Fin m → H,
      Function.Injective (fun v : V => fun i => ψ (ρ (e i) v)) := by
  let f := fun h => ψ.comp (ρ h).toLinearMap
  obtain ⟨m,hm,e,eq⟩ := spanning (K:=K) f
  rw [Module.finrank_linearMap_self] at hm
  refine ⟨m,hm,e,?_⟩
  intro v w same
  by_contra ne
  obtain ⟨g,ng⟩ := irr.detect (sub_ne_zero.mpr ne) np
  have mem : f g ∈ span K (Set.range (f ∘ e)) := by
    rw [eq]
    exact subset_span (Set.mem_range_self _)
  apply ng
  change f g (v-w) = 0
  generalize f g = φ at mem ⊢
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun same i)
  | zero => rfl
  | add x y _ _ a b => rw [LinearMap.add_apply,a,b,add_zero]
  | smul c x _ a => rw [LinearMap.smul_apply,a,smul_zero]

end BabaiDiameter.OrbitSize
