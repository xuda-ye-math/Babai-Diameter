import BabaiDiameter.Sections.Singleton
import BabaiDiameter.Escape.Quotient

/-! A faithful representation on a cover gives a quadratic degree bound for the central quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]

open Matrix Module
def Degree (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ d ∧
    ∃ ρ : G →* Matrix (Fin n) (Fin n) ℂ, Function.Injective ρ

theorem Degree.mono {d b : ℕ} (h : Degree G d) (le : d ≤ b) : Degree G b := by
  obtain ⟨n,p,k,ρ,i⟩ := h
  exact ⟨n,p,k.trans le,ρ,i⟩

theorem Degree.equiv {d : ℕ} (h : Degree G d) (e : H ≃* G) : Degree H d := by
  obtain ⟨n,p,k,ρ,i⟩ := h
  exact ⟨n,p,k,ρ.comp e.toMonoidHom,i.comp e.injective⟩

theorem of_central [Fintype I] [DecidableEq I] [Nonempty I] (q : H →* G)
    (onto : Function.Surjective q) (ker : q.ker = Subgroup.center H)
    (ρ : H →* Matrix I I ℂ) (inj : Function.Injective ρ) : Degree G (Fintype.card I ^ 2) := by
  let f := (QuotientGroup.quotientKerEquivOfSurjective q onto).symm.trans
    (QuotientGroup.quotientMulEquivOfEq ker)
  exact ⟨_,Escape.positive_dim ρ,Escape.dim_bound ρ,(Escape.linearQuotient ρ).comp f.toMonoidHom,
    (Escape.linear_faithful ρ inj).comp f.injective⟩

end BabaiDiameter.Sections
