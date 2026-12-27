module

public import CFSG.LieType.Steinberg.Adjoint.CertE6

public section

namespace CFSG.LieType.Steinberg.Adjoint

theorem e6AdjData_checkPairs_0 : e6AdjData.checkPairsRange 0 24 = true := by
  decide +kernel

theorem e6AdjData_checkPairs_1 : e6AdjData.checkPairsRange 24 24 = true := by
  decide +kernel

theorem e6AdjData_checkPairs_2 : e6AdjData.checkPairsRange 48 24 = true := by
  decide +kernel

end CFSG.LieType.Steinberg.Adjoint
