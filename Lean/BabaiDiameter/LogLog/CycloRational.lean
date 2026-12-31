import BabaiDiameter.LogLog.CycloSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Conjugates of an eigenvalue of a rational matrix are again eigenvalues. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Module.End

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {f : ℤ[X]} {z : ℂ}

def complexify (n : ℕ) : Matrix (Fin n) (Fin n) ℚ →+* Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLinAlgEquiv'.toRingHom.comp (algebraMap ℚ ℂ).mapMatrix

theorem complexify_apply (A : Matrix (Fin n) (Fin n) ℚ) :
    complexify n A = Matrix.toLin' (A.map (algebraMap ℚ ℂ)) := rfl

theorem complexify_relation (rel : aeval A f = 0) :
    aeval (complexify n A) (f.map (algebraMap ℤ ℂ)) = 0 := by
  have eq := f.map_aeval_eq_aeval_map (φ:=algebraMap ℤ ℂ) (ψ:=complexify n) (Subsingleton.elim _ _) A
  rw [← eq,rel,map_zero]

theorem eigen_integral (rel : aeval A f = 0) (eig : (complexify n A).HasEigenvalue z) :
    aeval z f = 0 := by
  have root := (isRoot_of_hasEigenvalue eig).dvd (minpoly.dvd ℂ _ (complexify_relation rel))
  rwa [IsRoot.def,eval_map,← aeval_def] at root

theorem eigen_nonzero (inv : IsUnit A) (eig : (complexify n A).HasEigenvalue z) : z ≠ 0 := by
  rintro rfl
  exact (spectrum.zero_notMem_iff ℂ).mpr (inv.map (complexify n))
    (hasEigenvalue_iff_mem_spectrum.mp eig)

theorem eigen_iff_charpoly : (complexify n A).HasEigenvalue z ↔ aeval z A.charpoly = 0 := by
  rw [hasEigenvalue_iff_isRoot_charpoly,complexify_apply,Matrix.charpoly_toLin',Matrix.charpoly_map,
    IsRoot.def,eval_map,aeval_def]

theorem eigen_conjugate (integral : IsIntegral ℤ z) (eig : (complexify n A).HasEigenvalue z)
    (t : ℂ) (root : aeval t (minpoly ℤ z) = 0) : (complexify n A).HasEigenvalue t := by
  apply eigen_iff_charpoly.mpr
  obtain ⟨p,hp⟩ := minpoly.dvd ℚ z (eigen_iff_charpoly.mp eig)
  have eq := rat_minpoly (minpoly.monic integral) (minpoly.irreducible integral)
    (minpoly.aeval ℤ z)
  rw [hp,← eq,map_mul,aeval_map_algebraMap,root,zero_mul]

end BabaiDiameter.LogLog.Cyclo
