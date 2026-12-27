module

public import CFSG.LieType.Chevalley.RootOps.CertTools

public section

namespace CFSG.LieType.Chevalley.RootOps

theorem d4_simpleRow_0 : simpleRow .D4 ⟨0, by decide⟩ = true := by
  decide +kernel

theorem d4_simpleRow_1 : simpleRow .D4 ⟨1, by decide⟩ = true := by
  decide +kernel

theorem d4_simpleRow_2 : simpleRow .D4 ⟨2, by decide⟩ = true := by
  decide +kernel

theorem d4_simpleRow_3 : simpleRow .D4 ⟨3, by decide⟩ = true := by
  decide +kernel

end CFSG.LieType.Chevalley.RootOps
