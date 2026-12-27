import BabaiDiameter.Exceptional.Galois
import CFSG.Adapters.TauCetiExceptional.ReeBridge

/-! The classification carrier realizes the small Ree model. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti CFSG.Blueprint

theorem small_model (a : ℕ) (v : (LieTypeIndex.reeG2 a).Valid) :
    ReeTitsModel (ValidLieTypeIndex.Group ⟨_,v⟩) .twistedG2 3 (2*a+1) := by
  have ha : 1 ≤ a := v.1
  let r : PrimePower := ⟨3,2*a+1,Nat.prime_three,by omega⟩
  obtain ⟨K,_,_,k⟩ := ground r
  change Nat.card K = 3^(2*a+1) at k
  obtain ⟨e⟩ := CFSG.TauCetiBridge.reeG2Bridge a v K k
  exact ⟨⟨Nat.prime_three,by omega,rfl,rfl,⟨a,rfl⟩,by omega⟩,a,rfl,
    K,inferInstance,inferInstance,k,⟨e.symm⟩⟩

end BabaiDiameter.Exceptional
