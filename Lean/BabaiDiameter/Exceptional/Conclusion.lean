import BabaiDiameter.Exceptional.Branches
import BabaiDiameter.ClassicalDegree.All

/-! Assembling the uniform estimates from the classical groups and the exceptional families. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti
universe u

theorem Families.lie (h : Families) : Lie constant exponent := by
  rintro ⟨i,v⟩ ft simple na
  cases i with
  | A r q => exact classical (@ClassicalDegree.carrier .linear r q v ft)
  | twistedA r q => exact classical (@ClassicalDegree.carrier .unitary r q v ft)
  | C r q => exact classical (@ClassicalDegree.carrier .symplectic r q v ft)
  | B r q => exact classical (@ClassicalDegree.carrier .oddOrthogonal r q v ft)
  | D r q => exact classical (@ClassicalDegree.carrier .evenPlus r q v ft)
  | twistedD r q => exact classical (@ClassicalDegree.carrier .evenMinus r q v ft)
  | E6 q => exact enlarge (h.e6 q v na)
  | E7 q => exact enlarge (h.e7 q v na)
  | E8 q => exact enlarge (h.e8 q v na)
  | F4 q => exact enlarge (h.f4 q v na)
  | G2 q => exact enlarge (h.g2 q v na)
  | twistedE6 q => exact enlarge (h.twistedE6 q v na)
  | trialityD4 q => exact enlarge (h.triality q v na)
  | suzuki m => exact enlarge (h.suzuki m v na)
  | reeG2 m => exact enlarge (h.reeG2 m v na)
  | reeF4 m => exact enlarge (h.reeF4 m v na)
  | tits => exact tits_case (@Finite.of_fintype _ ft)

theorem Families.diameter (h : Families) : Target.{u} :=
  fun cfsg => complete cfsg h.lie

end BabaiDiameter.Exceptional
