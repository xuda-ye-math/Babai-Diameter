module

public import CFSG.LieType.Chevalley.RootOps.Cover
public import CFSG.LieType.Chevalley.RootOps.Data.E8Comm

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem e8_repsCheck : repsCheck .E8 e8Reps = true := by
  decide +kernel

theorem e8_coverCheck : coverCheck .E8 e8Reps e8Cover = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
