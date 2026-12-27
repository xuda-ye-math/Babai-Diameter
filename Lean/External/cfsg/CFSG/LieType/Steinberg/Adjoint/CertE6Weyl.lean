module

public import CFSG.LieType.Steinberg.Adjoint.CertE6

public section

namespace CFSG.LieType.Steinberg.Adjoint

theorem e6AdjData_checkWeyl_0 : e6AdjData.checkWeylRange 0 24 = true := by
  decide +kernel

theorem e6AdjData_checkWeyl_1 : e6AdjData.checkWeylRange 24 24 = true := by
  decide +kernel

theorem e6AdjData_checkWeyl_2 : e6AdjData.checkWeylRange 48 24 = true := by
  decide +kernel

end CFSG.LieType.Steinberg.Adjoint
