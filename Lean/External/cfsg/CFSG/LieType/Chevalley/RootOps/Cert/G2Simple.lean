module

public import CFSG.LieType.Chevalley.RootOps.CertTools

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem g2_simpleRow_0 : simpleRow .G2 ⟨0, by decide⟩ = true := by
  decide +kernel

theorem g2_simpleRow_1 : simpleRow .G2 ⟨1, by decide⟩ = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
