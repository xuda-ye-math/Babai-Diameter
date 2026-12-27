module

public import CFSG.LieType.Chevalley.RootOps.Cover
public import CFSG.LieType.Chevalley.RootOps.Data.G2Comm

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem g2_repsCheck : repsCheck .G2 g2Reps = true := by
  decide +kernel

theorem g2_coverCheck : coverCheck .G2 g2Reps g2Cover = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
