import BabaiDiameter.LogLog.QuantumPlateau

/-! Explicit plateau parameters at radius T, for an input radius T^100. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Stationary

variable {d T δ : ℝ}

theorem radius (big : 10^30 ≤ T) :
    ∃ J : ℕ, 1 ≤ J ∧ T^5 ≤ (J:ℝ) ∧ (2*J+1)*T ≤ T^100 := by
  have p : 1 ≤ T := by linarith only [big]
  have tp := zero_lt_one.trans_le p
  have q : 1 ≤ T^5 := one_le_pow₀ p
  have lo := Nat.le_ceil (T^5)
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ T^5)
  refine ⟨⌈T^5⌉₊,by exact_mod_cast (q.trans lo),lo,?_⟩
  have a : 2*(⌈T^5⌉₊:ℝ)+1 ≤ 5*T^5 := by linarith only [hi,q]
  apply (mul_le_mul_of_nonneg_right a tp.le).trans
  apply le_trans _ (pow_le_pow_right₀ p (show 7 ≤ 100 by decide))
  linarith only [mul_le_mul_of_nonneg_right (show 5 ≤ T by linarith only [big])
    (by positivity : 0 ≤ T^6)]

theorem precision (big : 10^30 ≤ T) : 1/T^100 ≤ 1/32 := by
  have p : 1 ≤ T := by linarith only [big]
  apply one_div_le_one_div_of_le (by norm_num)
  have h : T^1 ≤ T^100 := pow_le_pow_right₀ p (by decide)
  rw [pow_one] at h
  linarith only [h,big]

theorem entropy_cost (dp : 1 ≤ d) (big : 10^30 ≤ T) (size : log (2*d) ≤ T)
    {J : ℕ} (jl : T^5 ≤ (J:ℝ)) :
    1000*(log d/J + 1/T^100 * log (2*d/(1/T^100))) ≤ (1/(2*T))^2 := by
  have p : 1 ≤ T := by linarith only [big]
  have tp := zero_lt_one.trans_le p
  have pd := zero_lt_one.trans_le dp
  have first : log d/J ≤ 1/T^4 := by
    have lg : log d ≤ T :=
      (log_le_log pd (by linarith only [pd] : d ≤ 2*d)).trans size
    have jp := lt_of_lt_of_le (by positivity : 0 < T^5) jl
    rw [div_le_div_iff₀ jp (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right lg (by positivity)).trans
      (by rw [← pow_succ']; exact jl)
  have high : log (2*d/(1/T^100)) ≤ 101*T := by
    rw [one_div,div_inv_eq_mul,log_mul (by positivity) (by positivity),log_pow]
    norm_num
    linarith only [size,log_le_self tp.le]
  have second : 1/T^100 * log (2*d/(1/T^100)) ≤ 101/T^4 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ T^4)
    have b : T^5 ≤ T^100 := pow_le_pow_right₀ p (by decide)
    linarith only [a,b]
  apply (mul_le_mul_of_nonneg_left (add_le_add first second) (by norm_num : (0:ℝ) ≤ 1000)).trans
  field_simp
  have t : T^1 ≤ T^2 := pow_le_pow_right₀ p (by decide)
  rw [pow_one] at t
  linarith only [t,big]

theorem displacement (big : 10^30 ≤ T) (gap : 1/T ≤ δ) :
    (δ/3)^2 ≤ δ^2/4-8/T^100 := by
  have p : 1 ≤ T := by linarith only [big]
  have tp := zero_lt_one.trans_le p
  have q : 8/T^100 ≤ (1/T)^2/8 := by
    field_simp
    have a : T^1 ≤ T^98 := pow_le_pow_right₀ p (by decide)
    rw [pow_one] at a
    linarith only [a,big]
  linarith only [q,pow_le_pow_left₀ (by positivity : 0 ≤ 1/T) gap 2,sq_nonneg δ]

end Stationary
end BabaiDiameter.LogLog.Quantum
