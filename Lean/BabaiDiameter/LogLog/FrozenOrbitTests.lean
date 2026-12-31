import BabaiDiameter.LogLog.FrozenOrbitCosts

/-! The restrictions include the original characters and every short
translate required by the next round. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}
variable [C.Normal] {p : Profile C l Z} {inc : B ≤ C}

theorem Profile.restricted_one (geom : Geometry (wordBalls T) l)
    {ψ : Additive C →+ AddCircle (1:ℝ)} (h : ψ ∈ p.chars) :
    ψ.comp (pull inc 1) ∈ p.restrictions inc j :=
  ⟨ψ,h,1,by rw [geom.zero]; exact add_nonneg reach_nonneg (by positivity),rfl⟩

theorem Profile.restricted_test (geom : Geometry (wordBalls T) l) (x : Additive B)
    (pass : ∀ χ ∈ p.restrictions inc j, ‖χ x‖ < 1/8) : l x.toMul.val ≤ (Z:ℝ)^276 := by
  have bound := p.test (pull inc 1 x) (fun ψ h =>
    pass (ψ.comp (pull inc 1)) (Profile.restricted_one geom h))
  rwa [pull_one] at bound

theorem Profile.Separates.restricted (sep : p.Separates) (geom : Geometry (wordBalls T) l)
    (x : Additive B) (pass : ∀ χ ∈ p.restrictions inc j, χ x = 0) : x = 0 := by
  have eq := sep (pull inc 1 x) (fun ψ h =>
    pass (ψ.comp (pull inc 1)) (Profile.restricted_one geom h))
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [← pull_one inc x,eq]
  rfl

theorem Profile.Ready.tests (ready : p.Ready inc (j+1)) (geom : Geometry (wordBalls T) l)
    (large : 10^10 ≤ Z) (H : Subgroup G) :
    ∃ P : Set (Additive B →+ AddCircle (1:ℝ)),
      (∀ y : Additive B, (∀ χ ∈ P, ‖χ y‖ < 1/8) → l y.toMul.val ≤ (Z:ℝ)^276) ∧
      (P = ∅ ∨ ((∀ y, (∀ χ ∈ P, χ y = 0) → y = 0) ∧
        ∃ X : Set (Additive B), AddSubgroup.closure X = ⊤ ∧
          (∀ x ∈ X, l x.toMul.val ≤ (Z:ℝ)^277) ∧ SmallTests P X H l Z)) ∧
      ∀ y, (∀ χ ∈ P, ‖χ y‖ ≤ (Z:ℝ)⁻¹^40) → p.Selected inc j y := by
  rcases ready with short | ⟨sep,X,gen,cost,tiny⟩
  · exact ⟨∅,fun y _ => short y,.inl rfl,fun _ _ => .inl short⟩
  refine ⟨p.restrictions inc j,Profile.restricted_test geom,
    .inr ⟨sep.restricted geom,X,gen,cost,?_⟩,?_⟩
  · rintro x hx _ ⟨ψ,hψ,g,hg,rfl⟩ h _ len y eq
    have fit := (add_le_add len le_rfl).trans (inner_reach (j:=j) large)
    exact (tiny x hx).after inc geom fit eq ψ hψ g hg
  · intro y pass
    exact .inr ⟨sep,fun ψ hψ g hg => pass (ψ.comp (pull inc g)) ⟨ψ,hψ,g,hg,rfl⟩⟩

end BabaiDiameter.LogLog.Frozen
