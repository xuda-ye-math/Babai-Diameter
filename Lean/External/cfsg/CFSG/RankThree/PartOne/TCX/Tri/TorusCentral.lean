module

public import CFSG.ClassicalInvolution.Orders.Twisted
public import CFSG.LieType.Chevalley.TwistedE6NormalForm

public section

namespace CFSG.RankThree.PartOne.TCX.Tri

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.Timmesfeld.ExceptionalOrders CFSG.ClassicalInvolution

section Coord

variable {τ : Tag} {K : Type} [Field K]

theorem torusCoordHom_eq_rootDiagUnit (c : Fin τ.rank → Kˣ) :
    ((torusCoordHom τ K c : torusGroup τ K) : ModGL τ K) =
      rootDiagUnit τ (zpowMatrix (G := Kˣ) τ.cartan c) := by
  refine Units.ext (rootModule_end_ext (fun j => ?_) fun α hα => ?_)
  · change _ = rootDiag (zpowMatrix (G := Kˣ) τ.cartan c) (hVec τ K j)
    rw [rootDiag_hVec, coe_torusCoordHom, list_ofFn_torusElt, list_prod_torusElt_hVec]
  · change _ = rootDiag (zpowMatrix (G := Kˣ) τ.cartan c) (rootVec τ K α)
    rw [rootDiag_rootVec _ hα, coe_torusCoordHom, list_ofFn_torusElt,
      list_prod_torusElt_rootVec hα, List.map_ofFn, List.prod_ofFn]
    congr 2
    have e : ∏ i : Fin τ.rank, ((fun p : Fin τ.rank × Kˣ => p.2 ^ (∑ k, τ.cartan p.1 k * α k)) ∘
        (fun i => (i, c i))) i = ∏ k, (∏ i, c i ^ τ.cartan i k) ^ α k := by
      simp only [Function.comp_apply, ← prod_zpow_eq_zpow_sum, zpow_mul]
      rw [Finset.prod_comm]
      simp only [Finset.prod_zpow]
    rw [e]
    rfl

end Coord

end CFSG.RankThree.PartOne.TCX.Tri
