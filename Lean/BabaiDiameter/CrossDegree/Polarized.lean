import BabaiDiameter.CrossDegree.Family

/-! A nondegenerate commutator pairing separates the unipotent family. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
open scoped commutatorElement
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* Module.End ℂ V}

theorem polarized {d : ℕ} (h : Sections.Degree G d)
    {K W : Type*} [Field K] [Finite K] [AddCommGroup W] [Finite W]
    (X Y : W → G) (z : K → G) (B : W → W → K)
    (add : ∀ a b, Y (a+b) = Y a * Y b)
    (zz : ∀ a b, z (a+b) = z a * z b) (faith : ∀ a, z a = 1 → a = 0)
    (comm : ∀ u v, ⁅X u,Y v⁆ = z (B u v))
    (full : ∀ v, v ≠ 0 → ∀ s, ∃ u, B u v = s) :
    Nat.card W ≤ d^2 := by
  obtain ⟨ι,i,eq⟩ := additive z zz faith
  refine family h ι i Y ?_
  intro a b ne k
  have e : (Y a)⁻¹ * Y b = Y (b - a) := by
    apply mul_left_cancel (a := Y a)
    rw [mul_inv_cancel_left,← add,add_sub_cancel]
  obtain ⟨u,hu⟩ := full (b-a) (sub_ne_zero.mpr ne.symm) k.toAdd
  rw [e,eq,← hu,← comm,← conj_eq_commutatorElement_mul]
  exact isConj_iff.mpr ⟨X u,rfl⟩

end BabaiDiameter.CrossDegree
