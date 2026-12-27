module

public import CFSG.LieType.Chevalley.RootOps.Instance

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem g2_tabCheck : tabCheck .G2 = true := by
  decide +kernel

theorem g2_allValid : allValid .G2 = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
