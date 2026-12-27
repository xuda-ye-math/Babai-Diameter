import BabaiDiameter.CrossDegree.Image
import Maroti.Unitary.Heisenberg

/-! The antidiagonal unitary group contains a Heisenberg image of index a power of the field size. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Maroti.Unitary CFSG.Open CFSG.ClassicalGroups.Unitary
  CFSG.LieType.Universal.Unitary

theorem unitary {K : Type} [Field K] [Finite K] {σ : K ≃+* K}
    (hσ : IsUnitaryInvolution σ) {m d : ℕ}
    (h : Sections.Degree (StatedProj (SU σ (m+2))) d) :
    Nat.card K ^ m ≤ d^2 := by
  rw [← index_heisZ hσ]
  apply image h ((heisNormToProj hσ m).comp (heisQ hσ m).subtype) _
    (exists_commutator_eq_of_not_mem_heisZ hσ m)
  rw [← Subgroup.map_map]
  exact map_heisZ_heisNormToProj_ne_bot hσ m

end BabaiDiameter.CrossDegree
