module

public import CFSG.LieType.Steinberg.Adjoint.CertPinnedInputs

public import CFSG.LieType.Steinberg.Adjoint.CertE8
public import CFSG.Blueprint.ChevalleyPinned

public section

namespace CFSG.LieType.Steinberg.Adjoint

open CFSG.Blueprint.Chevalley

namespace AdjData

variable {τ : Tag} (D : AdjData τ)

end AdjData

theorem f4Data_checkPinned : f4Data.checkPinned = true := by
  decide +kernel

theorem e8Data_checkPinned : e8Data.checkPinned = true := by
  decide +kernel

end CFSG.LieType.Steinberg.Adjoint
