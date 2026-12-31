import BabaiDiameter.LogLog.BridgeVolumeStep

/-! Upper and lower bounds on the squared volume of a product of differentials. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Volume
variable {p d : ℕ} {N : Scale}

theorem chain (L : List (ℝ × (E d →L[ℝ] E d)))
    (good : ∀ q ∈ L, GoodDerivative N q.1 q.2) (too_many : exp 600 * N.J < p * log N.R)
    (f : E p →ₗ[ℝ] E d) :
    ((forward L).toLinearMap.comp f).normDet ^ 2 ≤
      exp (p * (-498 * (L.map Prod.fst).sum)) * f.normDet ^ 2 := by
  induction L generalizing f with
  | nil =>
    change f.normDet ^ 2 ≤ _
    simp
  | cons q L ih =>
    rcases q with ⟨ε,A⟩
    have head : GoodDerivative N ε A := good (ε,A) (List.mem_cons_self ..)
    have tail : ∀ q ∈ L, GoodDerivative N q.1 q.2 :=
      fun q h => good q (List.mem_cons_of_mem _ h)
    change ((forward L).toLinearMap.comp (A.toLinearMap.comp f)).normDet^2 ≤ _
    apply (ih tail (A.toLinearMap.comp f)).trans
    apply (mul_le_mul_of_nonneg_left (one_step head too_many f) (exp_pos _).le).trans_eq
    rw [← mul_assoc, ← exp_add, List.map_cons, List.sum_cons]
    dsimp only
    congr 2
    ring

theorem min_norm (N : Scale) (f : E p →ₗ[ℝ] E d)
    (lower : ∀ x, ‖x‖ ≤ N.R^200 * ‖f x‖) :
    exp (p * (-400 * log N.R)) ≤ f.normDet^2 := by
  have hp : Module.finrank ℝ (E p) = p := by simp [E]
  obtain ⟨b,prod⟩ := singular_product f hp
  rw [prod, exp_nat_mul]
  have eq : exp (-400 * log N.R) = ((N.R^200)⁻¹)^2 := by
    rw [neg_mul,exp_neg,inv_pow,← pow_mul,
      show (400:ℝ) = ↑(200*2:ℕ) by norm_num,exp_nat_mul,exp_log N.Rp]
  rw [eq]
  apply le_trans _ (Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun _ : Fin p => ((N.R^200)⁻¹)^2) (fun _ _ => sq_nonneg _)
    (g := fun i => ‖f (b i)‖^2) ?_)
  · simp
  intro i _
  have h := lower (b i)
  rw [b.orthonormal.1 i] at h
  have rp := N.power_pos 200
  rw [← N.power_eq] at h ⊢
  exact pow_le_pow_left₀ (inv_nonneg.mpr rp.le)
    ((inv_le_iff_one_le_mul₀' rp).mpr h) 2

end Volume

end BabaiDiameter.LogLog.Bridge
