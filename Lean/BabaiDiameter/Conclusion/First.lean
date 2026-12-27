import BabaiDiameter.Conclusion.Slow
import BabaiDiameter.Conclusion.Apply

/-! The first application of the obstruction improves the coefficient to a negative log power. -/
set_option autoImplicit false
namespace BabaiDiameter.Critical
open Real Matrix Finset
universe u
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {k X c K : ℝ}
  {S : Finset G} {v : G → ℝ} {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}
  (h : Critical k X S v) (large : 10^132 ≤ k) (kp : 10^10 ≤ K) (fit : 12*K ≤ k)
  (wide : K ≤ log (log X)) (ob : LocalObstruction.{u,0} c K)
  (m : ModelAt v k X (radiusScale k X^40) M)
  (gap : minCoeff M (dispBall v (radiusScale k X^32)) ≤ 1-c)
  (first : SparseCentralizers (dispBall v (radiusScale k X^20))
    (log (S.card:ℝ)/(K*(1+12*log (log X)))))
include h large kp fit wide ob m gap first

theorem improved : minCoeff M (dispBall v (radiusScale k X^10)) < 1/(log X)^12 := by
  let : Nonempty (Fin d) := m.model.dimension
  obtain ⟨b,lo,hi,vol⟩ := h.interval
  have q := h.radius_exceeds.le
  have b1 := (one_le_pow₀ q).trans lo
  have bp := zero_le_one.trans b1
  have dbl := mul_le_mul_of_nonneg_right h.regime.log_six bp
  have base : radiusScale k X^10 ≤ 2*b := by linarith only [lo,bp]
  have lp : K ≤ log X := by linarith only [h.big,fit,kp]
  have wp : K ≤ 1+12*log (log X) := by linarith only [wide,kp]
  have kn : 0 ≤ K := by linarith only [kp]
  have wn := kn.trans wp
  have cover (n : ℕ) (ge : 11 ≤ n) :
      (log X)^6*b ≤ radiusScale k X^n := hi.trans (pow_le_pow_right₀ q ge)
  have le := m.improve h.regime ob lp wp h.regime.first_width bp (cover 40 (by decide))
    ((h.width_fit large kn fit).trans (h.log_volume b1)) vol
    (first.mono (disp_mono (cover 20 (by decide)))
      (div_le_div_of_nonneg_right (h.log_volume b1) (mul_nonneg kn wn)))
    ((minCoeff_mono (disp_mono (dbl.trans (cover 32 (by decide))))).trans gap)
  have eq : exp (1-(1+12*log (log X))) = 1/(log X)^12 := by
    rw [show 1-(1+12*log (log X)) = -((12:ℕ)*log (log X)) by norm_num,
      exp_neg,exp_nat_mul,exp_log h.regime.log_pos,one_div]
  exact (minCoeff_mono (disp_mono base)).trans_lt (le.trans_eq eq)

theorem degree : (log X)^12 ≤ 3*(d:ℝ) := by
  have q : 2 ≤ radiusScale k X := le_trans (by norm_num) h.regime.scale_large
  have step {n : ℕ} (np : n ≠ 0) : 2 ≤ radiusScale k X^n :=
    q.trans (le_self_pow₀ h.radius_exceeds.le np)
  apply h.improved_degree m.model (step (n:=10) (by decide))
    (disp_mono (pow_le_pow_right₀ h.radius_exceeds.le (by decide : 10 ≤ 40)))
    (h.initial_log_power large (by decide : 24 ≤ 10^20))
    (h.improved large kp fit wide ob m gap first).le
  apply (h.regime.precision (by decide : 12 ≤ 10^20)).trans
  exact one_div_le_one_div_of_le (pow_pos h.regime.log_pos _)
    (pow_le_pow_left₀ h.regime.log_pos.le (log_le_self h.regime.positive.le) _)

end BabaiDiameter.Critical
