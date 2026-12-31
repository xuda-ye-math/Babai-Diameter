import BabaiDiameter.LogLog.SlenderGramBounds

/-! A low-rank approximation to the coefficient table on a commuting set. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

theorem slender_gram {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (P ρ : Matrix I I ℂ)
    (proj : IsStarProjection P) (st : Quantum.State ρ) (supp : P*ρ=ρ) {W f R : ℝ}
    (wp : 10^30 ≤ W) (large : W ≤ R) (fp : 0 < f) (rank : (P.rank:ℝ) ≤ f)
    (cost : f*ρ.opNorm ≤ R^201) (Y : Finset G)
    (comm : ∀ y ∈ Y, ∀ z ∈ Y, Commute y z)
    (small : ∀ y ∈ Y, (U y*P-P*U y).frobeniusNorm ≤ √f/R^240)
    (coef : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ‖(ρ*U (y⁻¹*z)).trace‖ ≤ 1/W^40) :
    ∃ D : Matrix Y Y ℂ, (D.rank:ℝ) ≤ 2*f ∧ (∀ y, 1/2 ≤ ‖D y y‖) ∧
      (∀ y z, y ≠ z → ‖D y z‖ ≤ 1/W^30) := by
  obtain ⟨D,r,err⟩ := Slender.table U uni proj st supp Y comm
  have e (y z : Y) : ‖trace (ρ*U (y.val⁻¹*z.val)) - D y z‖ ≤ 1/W^40 :=
    (err y z).trans <| le_trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (small z.val z.property)
        (by norm_num)) (sqrt_nonneg _)) (Slender.residual_bound wp large fp cost)
  refine ⟨D,r.trans (mul_le_mul_of_nonneg_left rank (by norm_num)),?_,?_⟩
  · intro y
    have h := (norm_sub_norm_le _ _).trans (e y y)
    rw [inv_mul_cancel,map_one,Matrix.mul_one,st.2,norm_one] at h
    linarith only [h,Slender.half wp]
  · intro y z ne
    have a := coef _ y.property _ z.property (fun h => ne (Subtype.ext h))
    have h := e y z
    rw [norm_sub_rev] at h
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add h a).trans (Slender.sum_bound wp))

end BabaiDiameter.LogLog.Packing
