import BabaiDiameter.Exceptional.Galois
import CFSG.Adapters.TauCetiExceptional.EvenAll

/-! Transport of ordinary and twisted models for every characteristic. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.Even

theorem untwisted {τ : Tag} {c : PrimePower → LieTypeIndex} (b : UntwistedBridgeAll τ c)
    (r : PrimePower) (v : (c r).Valid) :
    UntwistedChevalleyModel (ValidLieTypeIndex.Group ⟨_,v⟩) τ r.card := by
  obtain ⟨K,_,_,k⟩ := ground r
  obtain ⟨e⟩ := b r v K k
  exact ⟨K,inferInstance,inferInstance,k,⟨e.symm⟩⟩

theorem twisted {t : TwistTag} {c : PrimePower → LieTypeIndex} (b : TwistedBridgeAll t c)
    (r : PrimePower) (v : (c r).Valid) :
    TwistedChevalleyModel (ValidLieTypeIndex.Group ⟨_,v⟩) t r.card := by
  obtain ⟨K,_,_,k,σ,eq⟩ := fields r (m:=t.order) (by cases t <;> decide)
  obtain ⟨e⟩ := b r v K k σ eq
  exact ⟨K,inferInstance,inferInstance,k,σ,eq,⟨e.symm⟩⟩

end BabaiDiameter.Exceptional
