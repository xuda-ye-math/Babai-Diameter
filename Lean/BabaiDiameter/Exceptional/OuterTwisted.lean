import BabaiDiameter.Exceptional.Ordinary
import CFSG.LieType.Chevalley.TwistedE6OuterOrder

/-! The graph-field and diagonal factors for twisted E6. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem twisted_outer (h : ChevalleyExceptionalModel G .twistedE6 p f) :
    (inn G).index ≤ 6*f := by
  obtain ⟨⟨hp,hf,_⟩,hm⟩ := h
  obtain ⟨K,_,_,σ,c,hσ,⟨e⟩⟩ := exists_mulEquiv_graphFixedRootGroup_card .E6 hp hf hm
  have eq : (inn G).index = (inn (graphFixedRootGroup .E6 K σ.toRingHom)).index :=
    Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv
  rw [eq]
  apply Nat.le_of_dvd (by omega)
  refine (card_outer_twistedE6RootGroup_dvd hp hf K c σ hσ).trans ?_
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left 3 (p^f+1))) f

end BabaiDiameter.Exceptional
