import BabaiDiameter.CrossDegree.Trace

/-! Trace separates the matrices of a family with conjugate differences. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
open scoped commutatorElement
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* Module.End ℂ V}

variable {A : Type*} [Fintype A]

theorem separate (w : A → Module.End ℂ V)
    (u : A → Module.End ℂ V) (ok : ∀ i, trace ℂ V (u i * w i) ≠ 0)
    (zero : ∀ i j, i ≠ j → trace ℂ V (u i * w j) = 0) :
    Fintype.card A ≤ finrank ℂ V ^ 2 := by
  have li : LinearIndependent ℂ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c sum i
    have t := congrArg (fun z => trace ℂ V (u i * z)) sum
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mul_zero,map_zero] at t
    rw [Finset.sum_eq_single i] at t
    · exact (mul_eq_zero.mp t).resolve_right (ok i)
    · intro j _ ne
      rw [zero i j (Ne.symm ne),mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have a := li.fintype_card_le_finrank
  change Fintype.card A ≤ finrank ℂ (V →ₗ[ℂ] V) at a
  rw [Module.finrank_linearMap,← sq] at a
  exact a

theorem independent (ρ : G →* Module.End ℂ V) {z : G}
    (nonzero : trace ℂ V (ρ z) ≠ trace ℂ V 1) (f : A → G)
    (off : ∀ i j, i ≠ j → IsConj ((f i)⁻¹ * f j) (z * ((f i)⁻¹ * f j))) :
    Fintype.card A ≤ finrank ℂ V ^ 2 := by
  apply separate (ρ ∘ f) (fun i => (ρ z-1) * ρ (f i)⁻¹)
  · intro i
    rw [Function.comp_apply,mul_assoc,← map_mul ρ,inv_mul_cancel,map_one ρ,
      mul_one,map_sub]
    exact sub_ne_zero.mpr nonzero
  · intro i j ne
    rw [Function.comp_apply,mul_assoc,← map_mul ρ,sub_mul,one_mul,← map_mul ρ,map_sub,
      same ρ (off i j ne),sub_self]

end BabaiDiameter.CrossDegree
