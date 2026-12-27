module

public import CFSG.LieType.Steinberg.TwistedE6.CertInputs

public import CFSG.LieType.Steinberg.TwistedE6.Transpose
public import CFSG.LieType.Steinberg.Minuscule.Cert

public section

namespace CFSG.LieType.Steinberg.TwistedE6

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.Minuscule

theorem checkPerm_eq : checkPerm = true := by
  decide +kernel

theorem checkRho_eq : checkRho = true := by
  decide +kernel

theorem checkTranspose_eq : checkTranspose = true := by
  decide +kernel

theorem checkSimple_eq : checkSimple = true := by
  decide +kernel

end CFSG.LieType.Steinberg.TwistedE6
