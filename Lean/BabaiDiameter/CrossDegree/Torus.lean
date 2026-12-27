import BabaiDiameter.CrossDegree.Family

/-! A diagonal action with many distinct weights bounds the field size. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
open scoped commutatorElement
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* Module.End ℂ V}

theorem torus {d : ℕ} (h : Sections.Degree G d)
    {K A : Type*} [Field K] [Finite K] [Finite A]
    (f : A → G) (z : K → G) (s : A → K)
    (zz : ∀ a b, z (a+b) = z a * z b) (faith : ∀ a, z a = 1 → a = 0)
    (conj : ∀ a k, f a * z k * (f a)⁻¹ = z (s a * k))
    (inj : Function.Injective s) :
    Nat.card A ≤ d^2 := by
  obtain ⟨ι,i,eq⟩ := additive z zz faith
  refine family h ι i f ?_
  intro a b ne k
  let r := s a * k.toAdd / (s a - s b)
  have e : s a * r = s a * k.toAdd + s b * r := by
    rw [← sub_eq_iff_eq_add,← sub_mul]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr (inj.ne ne))
  rw [eq]
  apply isConj_iff.mpr
  refine ⟨z r,?_⟩
  have t : f a * z r * (f a)⁻¹ = f a * z k.toAdd * (f a)⁻¹ * (f b * z r * (f b)⁻¹) := by
    rw [conj,conj,conj,← zz,e]
  calc
    _ = (f a)⁻¹ * (f a * z r * (f a)⁻¹) * f b * (z r)⁻¹ := by group
    _ = _ := by rw [t]; group

end BabaiDiameter.CrossDegree
