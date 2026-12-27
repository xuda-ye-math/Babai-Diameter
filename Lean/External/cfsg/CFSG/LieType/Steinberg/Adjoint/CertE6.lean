module

public import CFSG.LieType.Steinberg.Adjoint.CertE6Inputs

public import CFSG.LieType.Steinberg.Adjoint.Brackets

public section

namespace CFSG.LieType.Steinberg.Adjoint

theorem e6AdjData_checkTables : e6AdjData.checkTables = true := by
  decide +kernel

theorem e6AdjData_checkSimple : e6AdjData.checkSimple = true := by
  decide +kernel

theorem e6AdjData_checkPairNorm : e6AdjData.checkPairNorm = true := by
  decide +kernel

end CFSG.LieType.Steinberg.Adjoint
