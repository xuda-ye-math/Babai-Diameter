import BabaiDiameter.Carriers.Points

/-! The Geck carrier dimension is the sum of rank and number of roots. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti LowDegree
variable {n : ℕ}

theorem geck (i : ValidLieTypeIndex) (s : i.GeckGroup →* i.GeckGroup)
    (lo : 0 < i.dynkinType.rank + i.dynkinType.numRoots)
    (hi : i.dynkinType.rank + i.dynkinType.numRoots ≤ limit) :
    Bounded (FixedPointCandidate s) := by
  apply points i.geckPoints s
  · rwa [DynkinType.geckDim_eq_rank_add_numRoots]
  · rwa [DynkinType.geckDim_eq_rank_add_numRoots]

variable {q : PrimePower}

theorem e8 (hv : (LieTypeIndex.E8 q).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact geck i i.steinberg (by change 0 < 248; decide) (by change 248 ≤ limit; decide)

theorem f4 (hv : (LieTypeIndex.F4 q).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact geck i i.steinberg (by change 0 < 52; decide) (by change 52 ≤ limit; decide)

theorem g2 (hv : (LieTypeIndex.G2 q).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact geck i i.steinberg (by change 0 < 14; decide) (by change 14 ≤ limit; decide)

end BabaiDiameter.Carriers
