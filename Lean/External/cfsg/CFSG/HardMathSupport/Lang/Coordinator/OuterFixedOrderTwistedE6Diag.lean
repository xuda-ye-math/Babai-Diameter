module

public import CFSG.ClassicalInvolution.Orders.Twisted

public section

namespace CFSG.HardMathSupport.Lang.Coordinator

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.Timmesfeld.ExceptionalOrders CFSG.ClassicalInvolution

theorem zpowMatrix_cartan_mem_compatSubgroup {K : Type} [Field K] {σ : K →+* K}
    {c : Fin TwistTag.E6.tag.rank → Kˣ} (hc : c ∈ compatSubgroup (t := TwistTag.E6) σ) :
    zpowMatrix (G := Kˣ) TwistTag.E6.tag.cartan c ∈ compatSubgroup (t := TwistTag.E6) σ := by
  intro j
  simp only [zpowMatrix_apply, map_prod, map_zpow]
  rw [← Equiv.prod_comp TwistTag.E6.perm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hc i, TwistTag.cartan_perm]

end CFSG.HardMathSupport.Lang.Coordinator
