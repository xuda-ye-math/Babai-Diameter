import BabaiDiameter.LogLog.CycloFinite
import BabaiDiameter.LogLog.CycloPeak
import BabaiDiameter.LogLog.CycloWitness
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.DFinsupp

/-! An annihilating polynomial bounds every generalized eigenspace exponent. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Module.End

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {U : Module.End ℂ E} {p : ℂ[X]} {D : ℕ}

theorem block_exponent (pn : p ≠ 0) (deg : p.natDegree ≤ D) (zero : aeval U p = 0) (z : ℂ) :
    U.maxGenEigenspace z ≤ LinearMap.ker ((U - z • 1)^D) := by
  intro v hv
  obtain ⟨k,hk⟩ := (mem_maxGenEigenspace _ _ _).mp hv
  let r := rootMultiplicity z p
  have le : r ≤ D := by
    have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd p z) pn
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at h
    exact h.trans deg
  obtain ⟨q,hq,nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p pn z
  have cop := ((irreducible_X_sub_C z).isCoprime_or_dvd q).resolve_right nd
  obtain ⟨a,b,bez⟩ := cop.symm.pow_right (n:=k)
  have eq : (X-C z)^r = a*p + (b*(X-C z)^r)*(X-C z)^k := by
    calc
      _ = (a*q + b*(X-C z)^k) * (X-C z)^r := by rw [bez,one_mul]
      _ = _ := by rw [hq]; unfold r; ring
  have small : ((U - z • 1)^r) v = 0 := by
    have e := congrArg (fun t : ℂ[X] => (aeval U t) v) eq
    simp only [map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,map_add,
      map_mul,LinearMap.add_apply,mul_apply_eq_comp,zero,LinearMap.zero_apply,hk,map_zero,
      add_zero] at e
    exact e
  obtain ⟨m,em⟩ := Nat.exists_eq_add_of_le le
  rw [LinearMap.mem_ker,em,add_comm,pow_add,mul_apply_eq_comp,small,map_zero]

variable [FiniteDimensional ℂ E]

theorem spectrum_size (pn : p ≠ 0) (deg : p.natDegree ≤ D) (zero : aeval U p = 0) :
    ∃ S : Finset ℂ, S.card ≤ D ∧ ∀ z, U.HasEigenvalue z ↔ z ∈ S := by
  classical
  have size := (natDegree_le_of_dvd (minpoly.dvd ℂ U zero) pn).trans deg
  have ne : minpoly ℂ U ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral U)
  refine ⟨(minpoly ℂ U).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans size),?_⟩
  intro z
  rw [Multiset.mem_toFinset,mem_roots ne,hasEigenvalue_iff_isRoot]

theorem spectrum_sum {S : Finset ℂ} (spec : ∀ z, U.HasEigenvalue z ↔ z ∈ S)
    (kill : ∀ z, U.maxGenEigenspace z ≤ LinearMap.ker ((U - z • 1)^D)) (w : E) :
    ∃ u : ℂ → E, w = ∑ z ∈ S, u z ∧ ∀ z ∈ S, ((U - z • 1)^D) (u z) = 0 := by
  have all : ⊤ ≤ ⨆ z ∈ S, U.maxGenEigenspace z := by
    rw [← iSup_maxGenEigenspace_eq_top U]
    apply iSup_le
    intro z
    by_cases bot : U.maxGenEigenspace z = ⊥
    · rw [bot]; exact bot_le
    rw [maxGenEigenspace_eq] at bot
    have hz := (spec z).mp (hasEigenvalue_of_hasGenEigenvalue (hasGenEigenvalue_iff.mpr bot))
    exact le_iSup₂ (f:=fun z (_ : z ∈ S) => U.maxGenEigenspace z) z hz
  obtain ⟨u,e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum U.maxGenEigenspace w).mp
    (all Submodule.mem_top)
  exact ⟨fun z => u z,e.symm,fun z _ => kill z (u z).property⟩

end BabaiDiameter.LogLog.Cyclo
