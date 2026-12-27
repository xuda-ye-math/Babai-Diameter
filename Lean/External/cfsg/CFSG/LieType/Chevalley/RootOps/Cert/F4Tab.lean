module

public import CFSG.LieType.Chevalley.RootOps.Instance

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem f4_tabCheck : tabCheck .F4 = true := by
  decide +kernel

theorem f4_allValid : allValid .F4 = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
