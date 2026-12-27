import BabaiDiameter.Constituent.Actions
import BabaiDiameter.Constituent.Dichotomy

/-! The common kernel acts by commuting shears, so one constituent retains the simple quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

namespace Stable
variable {U : Submodule K V} (h : Stable ρ U)

theorem fixed {x : H} (hx : x ∈ h.sub.ker) (v : V) (hv : v ∈ U) :
    ρ x v = v := by
  have t := h.sub_apply x ⟨v,hv⟩
  rw [MonoidHom.mem_ker.mp hx] at t
  exact t.symm

theorem displace {x : H} (hx : x ∈ h.quot.ker) (v : V) : ρ x v - v ∈ U := by
  have t := h.quot_apply x v
  rw [MonoidHom.mem_ker.mp hx] at t
  apply Submodule.Quotient.mk_eq_zero _ |>.mp
  change U.mkQ (_ - _) = 0
  rw [map_sub,sub_eq_zero]
  exact t.symm

theorem commute {x y : H} (hx : x ∈ h.sub.ker ⊓ h.quot.ker)
    (hy : y ∈ h.sub.ker ⊓ h.quot.ker) : ρ x * ρ y = ρ y * ρ x := by
  apply LinearEquiv.ext
  intro v
  have a := h.fixed hx.1 _ (h.displace hy.2 v)
  have b := h.fixed hy.1 _ (h.displace hx.2 v)
  rw [map_sub,sub_eq_iff_eq_add] at a b
  rw [mul_apply_eq_comp,mul_apply_eq_comp,a,b]
  abel

theorem either [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    (onto : Function.Surjective π) (le : ρ.ker ≤ π.ker) :
    h.sub.ker ≤ π.ker ∨ h.quot.ker ≤ π.ker := by
  apply dichotomy na onto
  intro x hx y hy
  rw [← map_mul,← map_mul,← inv_mul_eq_one,← map_inv,← map_mul]
  apply MonoidHom.mem_ker.mp
  apply le
  rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,h.commute hx hy,inv_mul_cancel]

end Stable

end BabaiDiameter.Constituent
