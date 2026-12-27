import BabaiDiameter.Conclusion.Steps

/-! A slow-growth displacement interval in the range of the first count. -/
set_option autoImplicit false
namespace BabaiDiameter.Critical
open Real Finset
variable {G : Type*} [Group G] [Fintype G] [Nontrivial G] {k X : ℝ} {S : Finset G}
  {v : G → ℝ} (h : Critical k X S v)
include h

omit [Nontrivial G] in
theorem log_volume {b : ℝ} (hb : 1 ≤ b) :
    log (S.card:ℝ) ≤ log ((dispBall v b).card:ℝ) := by
  rw [h.first]
  exact disp_log _ zero_le_one hb

theorem interval :
    ∃ b : ℝ, radiusScale k X^10 ≤ b ∧ (log X)^6*b ≤ radiusScale k X^11 ∧
      log ((dispBall v ((log X)^6*b)).card:ℝ) ≤
        log ((dispBall v b).card:ℝ) + log ((dispBall v b).card:ℝ)/10^6 := by
  let B := fun i : ℕ => ((log X)^6)^i*radiusScale k X^10
  let f := fun i => log ((dispBall v (B i)).card:ℝ)
  have low (i : ℕ) : 1 ≤ B i :=
    (one_le_pow₀ h.radius_exceeds.le).trans (h.regime.from_ten i)
  have up : f (intervals X) ≤ log (S.card:ℝ)*allowance X :=
    (disp_log _ (zero_le_one.trans (low _)) (h.regime.fits le_rfl)).trans
      (h.ball_growth (by norm_num : 11 ≤ 1000))
  have change : f (intervals X)-f 0 ≤ intervals X*(log (S.card:ℝ)/10^6) := by
    have n := h.optimal.1.positive
    have ge : log (S.card:ℝ) ≤ f 0 := h.log_volume (low _)
    linarith only [up,ge,n,mul_le_mul_of_nonneg_right (Regime.interval_lower X) n.le]
  obtain ⟨i,hi,good⟩ := Testing.increment f (Regime.interval_pos X) change
  have eq : (log X)^6*B i = B (i+1) := by unfold B; rw [pow_succ]; ring
  refine ⟨B i,h.regime.from_ten _,?_,?_⟩
  · rw [eq]
    exact h.regime.fits hi
  · rw [eq]
    have ge : log (S.card:ℝ) ≤ f i := h.log_volume (low _)
    exact good.trans (add_le_add_right (div_le_div_of_nonneg_right ge (by norm_num)) _)

end BabaiDiameter.Critical
