import BabaiDiameter.Exceptional.Adjoint
import BabaiDiameter.Exceptional.Orbit
import CFSG.LieType.Chevalley.OddExceptionalOuterTwoRank

/-! Field size from degree, for ordinary and graph-twisted exceptional groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem ordinary {τ : Tag} (h : UntwistedChevalleyModel G τ q) : Growth G 1 q := by
  obtain ⟨K,_,_,c,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup τ h
  exact of_larger e c.ge (fun _ m => adjoint (τ:=τ) ⟨0,τ.rank_pos⟩ m)

theorem twisted_growth {t : TwistTag} (hp : p.Prime) (hf : 1 ≤ f)
    (h : TwistedChevalleyModel G t (p^f)) : Growth G 1 (p^f) := by
  obtain ⟨K,_,_,σ,c,hσ,⟨e⟩⟩ := exists_mulEquiv_graphFixedRootGroup_card t hp hf h
  exact twisted_field t c σ.toRingHom hσ e

end BabaiDiameter.Exceptional
