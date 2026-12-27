module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Algebra.CharP.Two

public section

namespace CFSG.Walter

open scoped MatrixGroups

section CharTwo

variable {K : Type*} [Field K] [CharP K 2]

theorem sl2_center_eq_bot_of_charTwo :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨c, hc, hcA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hc1 : c = 1 := CharTwo.sq_injective (by simpa using hc)
  rw [Subgroup.mem_bot]
  ext i j
  rw [← hcA, hc1]
  simp [Matrix.one_apply]

noncomputable def psl2MulEquivSL2OfCharTwo :
    PSL(2, K) ≃* Matrix.SpecialLinearGroup (Fin 2) K :=
  (QuotientGroup.quotientMulEquivOfEq sl2_center_eq_bot_of_charTwo).trans
    QuotientGroup.quotientBot

end CharTwo

end CFSG.Walter
