import BabaiDiameter.Exceptional.Chevalley

/-! Exceptional Chevalley models on the classification carriers. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti CFSG.Blueprint CFSG.TauCetiBridge.Even

theorem g2_model (q : PrimePower) (v : (LieTypeIndex.G2 q).Valid) :
    ChevalleyExceptionalModel (ValidLieTypeIndex.Group ⟨_,v⟩) .G2 q.p q.exponent :=
  ⟨⟨q.prime_p,q.exponent_pos,rfl,v.1⟩,untwisted chevalleyBridgesAll.g2 q v⟩

theorem f4_model (q : PrimePower) (v : (LieTypeIndex.F4 q).Valid) :
    ChevalleyExceptionalModel (ValidLieTypeIndex.Group ⟨_,v⟩) .F4 q.p q.exponent :=
  ⟨⟨q.prime_p,q.exponent_pos,rfl⟩,untwisted chevalleyBridgesAll.f4 q v⟩

theorem e6_model (q : PrimePower) (v : (LieTypeIndex.E6 q).Valid) :
    ChevalleyExceptionalModel (ValidLieTypeIndex.Group ⟨_,v⟩) .E6 q.p q.exponent :=
  ⟨⟨q.prime_p,q.exponent_pos,rfl⟩,untwisted chevalleyBridgesAll.e6 q v⟩

theorem e7_model (q : PrimePower) (v : (LieTypeIndex.E7 q).Valid) :
    ChevalleyExceptionalModel (ValidLieTypeIndex.Group ⟨_,v⟩) .E7 q.p q.exponent :=
  ⟨⟨q.prime_p,q.exponent_pos,rfl⟩,untwisted chevalleyBridgesAll.e7 q v⟩

theorem e8_model (q : PrimePower) (v : (LieTypeIndex.E8 q).Valid) :
    ChevalleyExceptionalModel (ValidLieTypeIndex.Group ⟨_,v⟩) .E8 q.p q.exponent :=
  ⟨⟨q.prime_p,q.exponent_pos,rfl⟩,untwisted chevalleyBridgesAll.e8 q v⟩

theorem twistede6_model (q : PrimePower) (v : (LieTypeIndex.twistedE6 q).Valid) :
    ChevalleyExceptionalModel (ValidLieTypeIndex.Group ⟨_,v⟩) .twistedE6 q.p q.exponent :=
  ⟨⟨q.prime_p,q.exponent_pos,rfl⟩,twisted chevalleyBridgesAll.twistedE6 q v⟩

theorem trialityd4_model (q : PrimePower) (v : (LieTypeIndex.trialityD4 q).Valid) :
    ChevalleyExceptionalModel (ValidLieTypeIndex.Group ⟨_,v⟩) .trialityD4 q.p q.exponent :=
  ⟨⟨q.prime_p,q.exponent_pos,rfl⟩,twisted chevalleyBridgesAll.trialityD4 q v⟩

end BabaiDiameter.Exceptional
