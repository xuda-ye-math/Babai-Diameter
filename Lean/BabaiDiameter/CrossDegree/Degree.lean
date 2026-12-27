import BabaiDiameter.CrossDegree.Independent
import BabaiDiameter.Sections.Degree

/-! Transfer of a faithful matrix representation to linear endomorphisms. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
variable {G : Type*} [Group G]

theorem of_degree {n : ℕ} (h : Sections.Degree G n) :
    ∃ (m : ℕ) (_ : 0 < m) (_ : m ≤ n)
      (ρ : G →* Module.End ℂ (Fin m → ℂ)), Function.Injective ρ := by
  obtain ⟨m,p,le,σ,inj⟩ := h
  let e := (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin m))).symm
  exact ⟨m,p,le,e.toMonoidHom.comp σ,e.injective.comp inj⟩

end BabaiDiameter.CrossDegree
