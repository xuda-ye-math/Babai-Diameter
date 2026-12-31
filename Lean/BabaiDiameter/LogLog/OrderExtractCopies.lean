import BabaiDiameter.LogLog.OrderExtractScale

/-! Scale and error budget for the direct sum of copies. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Extract

variable {K F d L : ℝ} (big : 10^30 ≤ K)

include big

theorem copy_count {r N : ℕ} (dp : 1 ≤ d) (rd : (r:ℝ) ≤ d)
    (nl : d*K^600 ≤ (N:ℝ)) :
    r < N ∧ 2*(r:ℝ) ≤ (N:ℝ) ∧ (r:ℝ) ≤ (N:ℝ)/K^50 := by
  have p := kp big
  have a : 2*d ≤ (N:ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (lower big (by decide) (by norm_num)) (zero_le_one.trans dp)).trans nl
  refine ⟨Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [dp,rd,a]),
    by linarith only [rd,a],?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul rd (pow_le_pow_right₀ (k1 big) (by decide)) (by positivity)
    (zero_le_one.trans dp)).trans nl

theorem copy_price {r : ℝ} (n : ℕ) (dp : 1 ≤ d) (small : d*K^(n+1+99) ≤ F)
    (rle : r ≤ (⌈d*K^n⌉₊:ℝ)) : 10^8*r*log (2*K) ≤ F := by
  have p := kp big
  have q := zero_lt_one.trans_le dp
  have l : 1 ≤ 2*K := by linarith only [big]
  have dv : 1 ≤ d*K^n := one_le_mul_of_one_le_of_one_le dp (one_le_pow₀ (k1 big))
  have a : r ≤ 2*(d*K^n) := by
    have e := Nat.ceil_lt_add_one (zero_le_one.trans dv)
    rw [two_mul]
    exact rle.trans (e.le.trans (add_le_add le_rfl dv))
  have b : log (2*K) ≤ 2*K := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 2*K by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) b
    (log_nonneg l) (by positivity)).trans ?_
  rw [show 10^8*(2*(d*K^n))*(2*K) = 4*10^8*(d*K^(n+1)) by rw [pow_succ K n]; ring]
  have coef : 4*10^8 ≤ K^99 := lower big (by decide) (by norm_num)
  refine (mul_le_mul_of_nonneg_right coef (by positivity : 0 ≤ d*K^(n+1))).trans ?_
  rw [mul_comm (K^99),mul_assoc,←pow_add]
  exact small

theorem copy_comm {x y r N a : ℝ} (xp : 0 ≤ x) (np : 0 ≤ N) (rp : 0 ≤ r)
    (near : N ≤ 2*r) (cost : a ≤ N/K^50)
    (h : x^2 ≤ 1000*(1/K^810)) (copied : y^2 ≤ 2*a + 2*N*x) :
    y^2 ≤ r/K^40 := by
  have p := kp big
  have xle : x ≤ 1/K^50 := by
    rw [←sq_le_sq₀ xp (by positivity),div_pow,one_pow,←pow_mul]
    rw [←mul_div_assoc] at h
    exact h.trans (absorb big (show 50*2 < 810 by decide) (by norm_num) zero_le_one)
  have h₁ := mul_le_mul_of_nonneg_left xle np
  have h₂ := div_le_div_of_nonneg_right near (by positivity : 0 ≤ K^50)
  have h₃ := absorb big (show 40 < 50 by decide) (show (8:ℝ) ≤ 10^30 by norm_num) rp
  simp only [div_eq_mul_inv] at cost h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,cost,copied]

omit big in
theorem copy_trace {r N : ℝ} (np : 0 < N) (cost : r ≤ N/K^50) :
    2*r/N ≤ 2/K^50 := by
  rw [div_le_iff₀ np]
  exact (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Extract
end BabaiDiameter.LogLog.Orders
