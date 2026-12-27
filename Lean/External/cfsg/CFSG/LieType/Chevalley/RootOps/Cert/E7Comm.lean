module

public import CFSG.LieType.Chevalley.RootOps.Cover
public import CFSG.LieType.Chevalley.RootOps.Data.E7Comm

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem e7_repsCheck : repsCheck .E7 e7Reps = true := by
  decide +kernel

theorem e7_coverCheck : coverCheck .E7 e7Reps e7Cover = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
