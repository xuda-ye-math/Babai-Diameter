import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import BabaiDiameter.Basic

/-! A nontrivial subgroup is detectable by the character of a faithful complex representation. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
open scoped commutatorElement
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem same (ρ : G →* Module.End ℂ V) {x y : G} (h : IsConj x y) :
    trace ℂ V (ρ y) = trace ℂ V (ρ x) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [map_mul ρ,map_mul ρ,trace_mul_cycle,← map_mul ρ,inv_mul_cancel,map_one ρ,one_mul]

theorem nontrivial [Fintype G] [Nontrivial G] (inj : Function.Injective ρ) :
    ∃ x : G, trace ℂ V (ρ x) ≠ trace ℂ V 1 := by
  by_contra! no
  let c : ℂ := (Fintype.card G:ℂ)⁻¹
  let a := c • ∑ g, ρ g
  have cancel (w : Module.End ℂ V) : c • Fintype.card G • w = w := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,show c * Fintype.card G = 1 from
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),one_smul]
  have fixed (g : G) : ρ g * a = a := by
    unfold a
    rw [mul_smul_comm,Finset.mul_sum]
    simp only [← map_mul]
    rw [show (∑ x : G, ρ (g*x)) = _ from Equiv.sum_comp (Equiv.mulLeft g) ρ]
  have idem : IsIdempotentElem a := by
    change (c • ∑ g, ρ g) * a = a
    rw [smul_mul_assoc,Finset.sum_mul]
    simp only [fixed,Finset.sum_const,Finset.card_univ,cancel]
  have tr : trace ℂ V (1-a) = 0 := by
    have ta : trace ℂ V a = trace ℂ V 1 := by
      unfold a
      rw [map_smul,map_sum]
      simp only [no,Finset.sum_const,Finset.card_univ]
      simpa only [map_smul,map_nsmul] using congrArg (trace ℂ V) (cancel 1)
    rw [map_sub,ta,sub_self]
  have ea := (sub_eq_zero.mp (LinearMap.IsIdempotentElem.trace_eq_zero_iff idem.one_sub |>.mp tr)).symm
  obtain ⟨x,nx⟩ := exists_ne (1:G)
  exact nx (inj (by simpa only [ea,mul_one,map_one] using fixed x))

end BabaiDiameter.CrossDegree
