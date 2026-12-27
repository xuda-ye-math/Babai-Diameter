module

public import CFSG.LieType.Chevalley.RootOps.Cover
public import CFSG.LieType.Chevalley.RootOps.Data.E6Comm

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem e6_repsCheck : repsCheck .E6 e6Reps = true := by
  decide +kernel

theorem e6_coverCheck : coverCheck .E6 e6Reps e6Cover = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
