module

public import CFSG.LieType.Chevalley.RootOps.Cover
public import CFSG.LieType.Chevalley.RootOps.Data.F4Comm

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem f4_repsCheck : repsCheck .F4 f4Reps = true := by
  decide +kernel

theorem f4_coverCheck : coverCheck .F4 f4Reps f4Cover = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
