module

public import CFSG.LieType.Chevalley.RootOps.Instance

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem e7_tabCheck : tabCheck .E7 = true := by
  decide +kernel

theorem e7_allValid : allValid .E7 = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
