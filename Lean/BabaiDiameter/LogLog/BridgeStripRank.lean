import BabaiDiameter.LogLog.BridgeStripScale

/-! Rank estimates at the selected threshold and at the bottom of the strip grid. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

variable {N : Scale} {L : List (ℝ × (E d →L[ℝ] E d))}

namespace Diag

theorem range_min (q : Diag (gram C)) {θ : ℝ} (lo : base N ≤ θ)
    (x : E d) (hx : x ∈ LinearMap.range (q.P θ).toLinearMap) :
    ‖x‖ ≤ N.R^200 * ‖adjoint C x‖ := by
  have h : 1 / N.power 400 ≤ θ :=
    (one_div_le_one_div_of_le (N.power_pos _) (N.power_mono (by decide : 350 ≤ 400))).trans lo
  have a := (mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)).trans (q.lower_range θ x hx)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (N.power_pos _),mul_comm] at a
  rw [← N.power_eq]
  apply le_of_sq_le_sq _ (mul_nonneg (N.power_pos _).le (norm_nonneg _))
  rw [mul_pow,N.power_sq]
  exact a

variable (q : Diag (gram (forward L)))

theorem projection_rank (good : ∀ p ∈ L, GoodDerivative N p.1 p.2)
    (budget : log N.R ≤ (L.map Prod.fst).sum) {θ : ℝ} (lo : base N ≤ θ) :
    (Module.finrank ℝ (LinearMap.range (q.P θ).toLinearMap):ℝ) * log N.R ≤ exp 600 * N.J :=
  adjoint_rank good budget _ (q.range_min lo)

theorem above_count (good : ∀ p ∈ L, GoodDerivative N p.1 p.2)
    (budget : log N.R ≤ (L.map Prod.fst).sum) : ((q.above (base N)).card:ℝ) ≤ N.R*N.J := by
  have k := q.projection_rank good budget (le_refl (base N))
  rw [q.P_rank] at k
  have b : exp 600 ≤ N.R := (exp_le_exp.mpr (by norm_num : (600:ℝ) ≤ 10^6)).trans N.large
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by linarith only [N.log_large] : 1 ≤ log N.R)).trans
    (k.trans (mul_le_mul_of_nonneg_right b N.Jp.le))

theorem select (good : ∀ p ∈ L, GoodDerivative N p.1 p.2)
    (budget : log N.R ≤ (L.map Prod.fst).sum) :
    ∃ θ ∈ Icc (base N) (2*base N), N.power 518 * (q.band θ (gap N)).card ≤ N.R*N.J := by
  obtain ⟨n,hn,f⟩ := q.few (a:=base N) (gap_pos N) (cells_pos N)
  exact ⟨_,center_bounds N hn,(mul_le_mul_of_nonneg_right (cells_lo N)
    (Nat.cast_nonneg _)).trans (f.trans (q.above_count good budget))⟩

end Diag

end Strip

end BabaiDiameter.LogLog.Bridge
