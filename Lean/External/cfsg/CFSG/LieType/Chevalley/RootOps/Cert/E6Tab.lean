module

public import CFSG.LieType.Chevalley.RootOps.Instance

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem e6_tabCheck : tabCheck .E6 = true := by
  decide +kernel

theorem e6_allValid : allValid .E6 = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
