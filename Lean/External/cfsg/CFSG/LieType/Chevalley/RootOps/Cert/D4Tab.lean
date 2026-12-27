module

public import CFSG.LieType.Chevalley.RootOps.Instance

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem d4_tabCheck : tabCheck .D4 = true := by
  decide +kernel

theorem d4_allValid : allValid .D4 = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
