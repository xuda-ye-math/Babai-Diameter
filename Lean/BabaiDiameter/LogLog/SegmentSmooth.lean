import BabaiDiameter.LogLog.SegmentSmoothCost

/-! A common scale for the short-order estimates and the small coefficient test. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped Classical ComplexOrder MatrixOrder

set_option maxRecDepth 4096 in
theorem smooth {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}
    (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    (tiny : Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ))) :
    ∃ u : ℝ, ∃ one : 1 ≤ u, s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ) ∧
      x.fLog (s.W^300*u) ≤ x.fLog u+x.base/1000 ∧
      Orders.Available (x.balls.dilate (zero_le_one.trans one)) s.W (x.fLog u) ∧
      ∃ σ : Matrix a.J a.J ℂ, Quantum.State σ ∧ a.W*a.Wᴴ*σ=σ ∧
        x.base*σ.opNorm ≤ (s.R:ℝ)^201 ∧
        ∀ z ∈ x.balls.sets ((s.R:ℝ)^(0.05:ℝ)), z ≠ 1 →
          ‖(σ*a.U z).trace‖ ≤ 1/s.W^40 := by
  have up := mul_nonneg (pow_nonneg (Smooth.height_pos s).le 6) zero_le_one
  have inc := (Smooth.test s).trans (Smooth.fit s)
  have cen : Thin x.balls (Smooth.height s^6*1) (x.base/(r.d.K*Smooth.height s)) :=
    tiny.mono up (inc.trans (rpow_le_rpow_of_exponent_le s.R1 (by norm_num)))
      (div_le_div_of_nonneg_left a.bp.le
        (mul_pos (by linarith only [r.d.large]) (Smooth.height_pos s)) (Smooth.toll r))
  obtain ⟨σ,state,supp,cost,leak,coef⟩ := a.detect w r st thin (le_refl 1) (Smooth.low r) (Smooth.high s)
    (Smooth.setup a w r) (inc.trans (rpow_le_rpow_of_exponent_le s.R1 (by norm_num)))
    (Smooth.growth st up (Smooth.test s)) cen
  refine ⟨1,le_rfl,Smooth.fit s,Smooth.growth st (mul_nonneg (pow_nonneg s.Wp.le _) zero_le_one) le_rfl,
    Smooth.available a w σ state supp cost leak coef,σ,state,supp,cost,?_⟩
  intro z hz nz
  exact ((coef z hz nz).trans (Smooth.coefficient s)).trans
    (one_div_le_one_div_of_le (pow_pos s.Wp 40) (pow_le_pow_right₀ s.W1 (by decide)))

end BabaiDiameter.LogLog.Bridge.Segment
