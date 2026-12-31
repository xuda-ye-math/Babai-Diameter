import BabaiDiameter.LogLog.BridgeExpansionOrbit

/-! A common law and an affine expansion for every column of a path. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem expansion {G : Type} [Group G] [Fintype G] {d : ℕ}
    {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}
    (p : Path N U v w L)
    (budget : ((L.map Step.data).map Prod.fst).sum ≤ 2*N.m*(log N.R+1))
    {f r : ℝ} (large : N.J ≤ f) (rp : 0 < r) (hi : r ≤ N.R^(0.4:ℝ))
    {ι κ : Type} [Nonempty ι] [Fintype ι] [Fintype κ]
    (g : κ → ι → G) (bd : ∀ j i, ‖U (g j i) v-v‖ ≤ r) :
    let τ := N.R^4/f
    let C := forward (L.map Step.data)
    let a := fun j i => r⁻¹ • (U (g j i) v-v)
    ∃ μ : Law ι, (∀ A : Finset ι, 1/2 ≤ μ.pr (fun i => i ∈ A) →
      A.Nonempty ∧ log (Fintype.card ι:ℝ)-(Fintype.card κ:ℝ)/τ-log 2 ≤ log (A.card:ℝ)) ∧
    ∀ j, let b := fun i => a j i - ∑ l, μ.mass l • a j l
         (∀ T : E d →L[ℝ] E d, μ.ex (fun i => ‖T (b i)‖^2) ≤ τ/2*hs2 T) ∧
         ∃ A : E d, ‖A‖ ≤ N.R^(0.001:ℝ)*r ∧
           μ.ex (fun i => ‖(U (g j i) w-w)-A-r • C (b i)‖^2) ≤ (r/N.R^94)^2 := by
  intro τ C a
  have tp : 0 < τ := div_pos (pow_pos N.Rp _) (N.Jp.trans_le large)
  have norm (j : κ) (i : ι) : ‖a j i‖ ≤ 1 := Expansion.normalized rp (bd j i)
  have bound (i : ι) : ∑ j, ‖a j i‖^2 ≤ (Fintype.card κ:ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => pow_le_one₀ (norm_nonneg _) (norm j i) (n := 2))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using h
  obtain ⟨μ,_,size,prox⟩ := tilt_law a bound tp
  refine ⟨μ,size,?_⟩
  intro j b
  let m := ∑ i, μ.mass i • a j i
  have m1 : ‖m‖ ≤ 1 := Expansion.mean_norm μ (norm j)
  have near : ‖r • m‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg rp.le]
    exact mul_le_of_le_one_right rp.le m1
  have sm (i : ι) : ‖b i‖ ≤ 100 :=
    (norm_sub_le (a j i) m).trans (by linarith only [m1,norm j i])
  exact ⟨(prox j).second_sharp, applyPath L (r • m), p.image_bound budget near,
    p.expansion_error budget rp hi μ (g j) (bd j) _ near b
      (fun i => Expansion.recenter rp _ m) ((prox j).mono (N.expansion_proxy large)) sm⟩

end BabaiDiameter.LogLog.Bridge
