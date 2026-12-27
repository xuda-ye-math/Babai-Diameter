import BabaiDiameter.Width.Coefficient

/-! Passing from the irreducible Fourier bound to arbitrary finite unitary actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

theorem Mix.coeff (h : Mix μ a) (ρ : UnitaryRep G I) (v w : I → ℂ) :
    ‖cx μ (fun g => ip v (ρ g *ᵥ w)) - cx (unif G) (fun g => ip v (ρ g *ᵥ w))‖ ≤
      a * ((l2Norm v ^ 2 + l2Norm w ^ 2)/2) := by
  obtain ⟨ι,f,d,φ,hφ⟩ := UnitaryRep.exists_isCompleteFamily G
  obtain ⟨V,H⟩ := hφ.exists_isDecomposition ρ (a:=fun i => multiplicity (φ i) ρ) (fun _ => rfl)
  simp only [inner_sum H v w,cx_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun i _ => h.inner _ (hφ.isIrreducible i.1)
    ((V i)ᴴ *ᵥ v) ((V i)ᴴ *ᵥ w))).trans_eq ?_
  rw [← mul_sum,← sum_div,sum_add_distrib,norms H,norms H]

theorem Mix.diagonal (h : Mix μ a) (ρ : UnitaryRep G I) (v : I → ℂ) :
    ‖cx μ (fun g => ip v (ρ g *ᵥ v)) - cx (unif G) (fun g => ip v (ρ g *ᵥ v))‖ ≤
      a * l2Norm v ^ 2 := by
  simpa only [add_self_div_two] using h.coeff ρ v v

end BabaiDiameter.Width
