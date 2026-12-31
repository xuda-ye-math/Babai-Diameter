import BabaiDiameter.LogLog.OrderExtractScale

/-! Quantitative entropy plateau and rank estimates at the common scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Extract

variable {K F d L : ℝ} (big : 10^30 ≤ K)

theorem supported {I : Type} [Fintype I] {E ρ : Matrix I I ℂ} (supp : E*ρ = ρ)
    (rank : (E.rank:ℝ) ≤ d) : (ρ.rank:ℝ) ≤ d := by
  have h := rank_mul_le_left E ρ
  rw [supp] at h
  exact (Nat.cast_le.mpr h).trans rank

include big

theorem common_budget {J : ℕ} (jl : K^250 ≤ (J:ℝ))
    (lp : 1 ≤ L) (logs : log (2*L) ≤ K^2) :
    1000*(log L/J + 1/K^1000*log (2*L/(1/K^1000))) ≤ 1/K^240 := by
  have p := kp big
  have l := zero_lt_one.trans_le lp
  have logL := (log_le_log l (show L ≤ 2*L by linarith only [l])).trans logs
  have left : log L/J ≤ 1/K^248 := by
    have jp : 0 < (J:ℝ) := lt_of_lt_of_le (by positivity) jl
    refine (div_le_div_of_nonneg_right logL jp.le).trans ?_
    refine (div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) jl).trans ?_
    rw [show K^250 = K^2*K^248 by rw [←pow_add],←div_div,div_self (by positivity)]
  have cap : log (2*L/(1/K^1000)) ≤ 1001*K^2 := by
    rw [log_div (by positivity) (by positivity),one_div,log_inv,log_pow]
    have km : K ≤ K^2 := le_self_pow₀ (k1 big) (by decide)
    norm_num
    linarith only [logs,km,Real.log_le_sub_one_of_pos p]
  have right : 1/K^1000 * log (2*L/(1/K^1000)) ≤ 1001/K^248 := by
    refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 1/K^1000)).trans ?_
    refine (mul_le_mul_of_nonneg_right (reciprocal big (show 250 ≤ 1000 by decide))
      (show 0 ≤ 1001*K^2 by positivity)).trans ?_
    rw [show K^250 = K^2*K^248 by rw [←pow_add]]
    field_simp
    exact le_rfl
  have h := absorb big (show 240 < 248 by decide)
    (show (1002000:ℝ) ≤ 10^30 by norm_num) zero_le_one
  simp only [div_eq_mul_inv] at left right h ⊢
  linarith only [left,right,h]

theorem rank_price {r : ℝ} (rd : r ≤ d) (small : 10^8*d*log (2*K) ≤ F) :
    10^8*r*log (2*K) ≤ F := by
  have l : 1 ≤ 2*K := by linarith only [big]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left rd (by positivity)) (log_nonneg l)).trans small

theorem domination (logs : log (2*L) ≤ K^2) :
    1000*(1+log (2*L)) ≤ K^3 := by
  have a := one_le_pow₀ (n := 2) (k1 big)
  have b := mul_le_mul_of_nonneg_right big (sq_nonneg K)
  linarith only [a,b,logs]

theorem comm_bound {r : ℝ} (rp : 0 ≤ r) : r/K^60 ≤ r/K^40 :=
  div_le_div_of_nonneg_left rp (pow_pos (kp big) 40)
    (pow_le_pow_right₀ (k1 big) (by decide))

end Extract
end BabaiDiameter.LogLog.Orders
