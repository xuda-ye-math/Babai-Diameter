module

public import CFSG.LieType.Chevalley.RootOps.Cover
public import CFSG.LieType.Chevalley.RootOps.Data.D4Comm

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem d4_repsCheck : repsCheck .D4 d4Reps = true := by
  decide +kernel

theorem d4_coverCheck : coverCheck .D4 d4Reps d4Cover = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
