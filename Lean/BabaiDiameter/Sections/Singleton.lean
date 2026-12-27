import BabaiDiameter.Sections.Quotient
import BabaiDiameter.Sections.Perfect
import BabaiDiameter.Sections.Factors

/-! The component above each individual coordinate is a short quasisimple cover. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {T : I → Type*} [∀ i, Group (T i)] {J K : Set I}

abbrev factor (T : I → Type*) [∀ i, Group (T i)] (i : I) : Subgroup (∀ i, T i) := block T {i}

theorem coordinate_commute {i j : I} (ne : i ≠ j) : ⁅factor T i,factor T j⁆ = ⊥ := by
  apply bot_unique
  have eq : factor T i ⊓ factor T j = ⊥ := by
    rw [factor,factor,intersection,show ({i} : Set I) ∩ {j} = ∅ by
      ext k; simp only [Set.mem_inter_iff,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
      exact fun h => ne (h.1.symm.trans h.2),empty]
  rw [← eq]
  exact le_inf (commutator_le_left _ _) (commutator_le_right _ _)

theorem eval_injective (i : I) :
    Set.InjOn (Pi.evalMonoidHom T i) (factor T i : Set (∀ i, T i)) := by
  intro x hx y hy e
  funext j
  by_cases h : j = i
  · subst j; exact e
  · exact (mem_block.mp hx _ h).trans (mem_block.mp hy _ h).symm

variable {V : BallSystem G} {q : G →* (∀ i, T i)} {r : ℝ} {W : Subgroup G}

def toFactor (q : G →* (∀ i, T i)) (W : Subgroup G) (i : I) :
    W →* T i := (Pi.evalMonoidHom T i).comp (q.comp W.subtype)

end BabaiDiameter.Sections
