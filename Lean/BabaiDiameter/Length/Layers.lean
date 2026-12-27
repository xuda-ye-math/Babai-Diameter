import BabaiDiameter.Length.Scale
import BabaiDiameter.Layers.Central

/-! A short, sparsely generated class-two subgroup capturing the soluble central layers. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers Subgroup
variable {G : Type*} [Group G]

variable [Finite G] {B : BallSystem G} {S : Finset G} {s X Y k : ℝ}

theorem capture (a : Generating B S s X) (U : Subgroup G) [U.Normal]
    [Group.IsSolvable U] (one : 1 ≤ X) (large : 16 ≤ Y) (le : X ≤ Y)
    (cost : (4:ℝ)^total X ≤ Y) :
    ∃ D : Subgroup G, D.Normal ∧ D ≤ U ∧ Two D ∧
      (∀ x ∈ B.sets (s*Y^30), x ∈ U → x ∈ centralizer (D : Set G) → x ∈ D) ∧
      ∃ A : Finset G, A ⊆ B.sets (s*Y^40) ∧ (A.card:ℝ) ≤ 5*X ∧ 1 ∈ A ∧
        (∀ x ∈ A, x⁻¹ ∈ A) ∧ Subgroup.closure (A : Set G) = D := by
  have b : Generating B S s Y := ⟨a.size.trans le,a.pos,a.short,a.gen⟩
  have sp := a.pos
  have yp : 0 ≤ Y := by linarith
  obtain ⟨D,n,d,two,ok,h⟩ := Layers.central b U (end_subgroup a.size U)
    (by positivity : 0 ≤ s*Y^30) (central_fit large sp cost)
  exact ⟨D,n,d,two,h,ok.sparse (by positivity) a.size one⟩

theorem central_layers (r : Regime k X) (a : Generating B S s X)
    (U : Subgroup G) [U.Normal] [Group.IsSolvable U] :
    ∃ D : Subgroup G, D.Normal ∧ D ≤ U ∧ Two D ∧
      (∀ x ∈ B.sets (s*stretch X^30), x ∈ U → x ∈ centralizer (D : Set G) → x ∈ D) ∧
      ∃ A : Finset G, A ⊆ B.sets (s*stretch X^40) ∧ (A.card:ℝ) ≤ 5*X ∧ 1 ∈ A ∧
        (∀ x ∈ A, x⁻¹ ∈ A) ∧ Subgroup.closure (A : Set G) = D :=
  capture a U r.xpos (scale_large r) (scale_le r) (scale_cost r)

end BabaiDiameter.Length
