import BabaiDiameter.Exceptional.Branches
import CFSG.LocalAnalysis.QuasithinUnique.B1.Suzuki
import CFSG.Models.BenderSuzuki

/-! Identifying Suzuki carriers with the four-dimensional finite-field model. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti CFSG.Blueprint CFSG.QuasithinUnique.B1

theorem suzuki_model (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid) :
    SuzukiModel (ValidLieTypeIndex.Group ⟨_,hv⟩) 2 (2*m+1) := by
  have hm : 1 ≤ m := hv.1
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmodel : CFSG.Theory.Comparator.SzModel m = CFSG.Open.Sz m :=
    CFSG.Models.benderSzModel_eq_sz m
  let toSz := (CFSG.BenderSuzuki.Catalog.groupEquivSuzukiMatrixGroup hv).trans
    ((MulEquiv.subgroupCongr (hmodel.symm.trans
      (CFSG.BenderSuzuki.szModel_eq_suzukiMatrixGroup m))).symm)
  have hcard : Nat.card (GaloisField 2 (2*m+1)) = 2^(2*m+1) :=
    GaloisField.card 2 (2*m+1) (by omega)
  let toBP := (toSz.trans (CFSG.ShultStronglyClosedTI.glaSzEquivNative m hm hcard).symm).trans
    (MulEquiv.subgroupCongr (suzukiGroup_eq_glaSzGroup m (GaloisField 2 (2*m+1))).symm)
  exact ⟨rfl,m,hm,GaloisField 2 (2*m+1),inferInstance,inferInstance,rfl,hcard,⟨toBP⟩⟩

end BabaiDiameter.Exceptional
