module

public import CFSG.LieType.Chevalley.RootOps.Instance

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem e8_tabCheck : tabCheck .E8 = true := by
  decide +kernel

theorem e8_allValid : allValid .E8 = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
