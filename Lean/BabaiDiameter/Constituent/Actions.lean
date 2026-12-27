import BabaiDiameter.Constituent.Invariant

/-! Actions on a stable subspace and its quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

namespace Stable
variable {U : Submodule K V} (h : Stable ρ U)

def sub : H →* (U ≃ₗ[K] U) where
  toFun x := (ρ x).ofSubmodules U U (h x)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change ρ 1 v.val = v.val
    rw [map_one]; rfl
  map_mul' x y := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change ρ (x*y) v.val = ρ x (ρ y v.val)
    rw [map_mul]; rfl

def quot : H →* ((V ⧸ U) ≃ₗ[K] (V ⧸ U)) where
  toFun x := Submodule.Quotient.equiv U U (ρ x) (h x)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨w,rfl⟩ := U.mkQ_surjective v
    change U.mkQ (ρ 1 w) = U.mkQ w
    rw [map_one]; rfl
  map_mul' x y := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨w,rfl⟩ := U.mkQ_surjective v
    change U.mkQ (ρ (x*y) w) = U.mkQ (ρ x (ρ y w))
    rw [map_mul]; rfl

theorem sub_apply (x : H) (v : U) : (h.sub x v).val = ρ x v.val := rfl

theorem quot_apply (x : H) (v : V) : h.quot x (U.mkQ v) = U.mkQ (ρ x v) := rfl

end Stable

end BabaiDiameter.Constituent
