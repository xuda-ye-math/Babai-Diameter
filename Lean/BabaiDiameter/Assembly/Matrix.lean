import BabaiDiameter.Assembly.Covers
import BabaiDiameter.Conclusion.Combine

/-! Quasipolynomial diameter from classification, matrix covers, the degree estimate and the outer index estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Assembly
open Natural TauCeti
open Real (log)
universe u

open CentralBounds
variable {b : ℕ} {C : ℝ}

theorem small (cfsg : ClassificationStatement.{0}) (cover : MatrixCovers)
    (degree : Expenses.DegreeBound.{0} C) (cc : 1 ≤ C)
    (outer : Passes.OuterIndex.{0} b) : QuasipolynomialDiameter.{0} := by
  classical
  obtain ⟨D,realize⟩ := cover
  have fp := factor_large cc b
  obtain ⟨K,allow⟩ := TransferCost.allowance degree cc outer
  obtain ⟨B,bp,ob⟩ := local_obstruction.{0,0} (c:=Motion.gapMargin)
    (by unfold Motion.gapMargin; norm_num) (by unfold Motion.gapMargin; norm_num)
  by_contra bad
  obtain ⟨k,X,G,grp,fin,simple,S,v,i,high,h,na,_,⟨e⟩⟩ := lie_of_failure cfsg bad
    (max D (max K (max (10^460) (max (10^26*factor b C)
      (max (10^16*factor b C*B) (Real.exp B)))))) 0 le_rfl
  simp only [max_le_iff] at high
  obtain ⟨ord,big,huge,fit,prod,wide⟩ := high
  obtain ⟨L,pars,le⟩ := allow h.regime big
  let : Fintype i.Group := Fintype.ofEquiv G e.toEquiv
  let : IsSimpleGroup i.Group := e.symm.isSimpleGroup
  have other : ¬ IsAlternatingCopy i.Group := by
    rintro ⟨n,hn,⟨j⟩⟩
    exact na ⟨n,hn,⟨e.trans j⟩⟩
  have size : D < Nat.card i.Group := by
    rw [← Nat.card_congr e.toEquiv]
    exact Nat.cast_lt.mp (ord.trans_lt h.order_gt)
  have a := (realize i (noncomm_image e h.nonabelian) other size).transfer e.symm
  have large := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 132 ≤ 460)).trans huge
  obtain ⟨⟨d,M,short,dim⟩,⟨m,N,long⟩⟩ := h.models_at large
  exact h.no_counts large ⟨h.regime,bp,fp,prod⟩ wide ob short dim
    (a.counts degree outer h pars le short long huge fit dim)

theorem of_covers (cfsg : ClassificationStatement.{0}) (cover : MatrixCovers)
    (degree : Expenses.DegreeBound.{0} C) (cc : 1 ≤ C)
    (outer : Passes.OuterIndex.{0} b) : QuasipolynomialDiameter.{u} :=
  diameter_of_indexed cfsg (indexed_of_diameter (small cfsg cover degree cc outer))

end BabaiDiameter.Assembly
