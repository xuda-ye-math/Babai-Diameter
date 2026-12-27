import BabaiDiameter.Uniform.Finite
import BabaiDiameter.Classification.Reduction

/-! Finite suprema over the sporadic candidates. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

open TauCeti

noncomputable def sporadicIndex : ℕ :=
  Finset.univ.sup (fun i : SporadicName => (inn i.Group).index)

theorem sporadic [Finite G] (h : 4*(sporadicMaximum:ℝ) ≤ C) (le : sporadicIndex ≤ b)
    (i : SporadicName) (e : G ≃* i.Group) : Bounds G C b := by
  let : Finite i.Group := Finite.of_equiv G e.toEquiv
  apply Bounds.equiv _ e
  apply fixed
  · apply le_trans _ h
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Finset.le_sup (f := fun j : SporadicName => Nat.card j.Group)
        (Finset.mem_univ i))) (by norm_num)
  · exact le_trans (Finset.le_sup (f := fun j : SporadicName => (inn j.Group).index)
      (Finset.mem_univ i)) le

end BabaiDiameter.Uniform
