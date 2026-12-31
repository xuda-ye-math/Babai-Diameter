import BabaiDiameter.LogLog.PackingBalanceKernel

/-! Numerical bounds for the distortion, sampling grid, and stability errors. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {k N : ℝ}

theorem n_large (big : 10^30 ≤ k) (nb : k^1000 ≤ N) : 32 ≤ N := by
  have kn : 1 ≤ k := by linarith only [big]
  exact (show 32 ≤ k from by linarith only [big]).trans
    ((le_self_pow₀ kn (by decide)).trans nb)

theorem rec_bound (big : 32 ≤ N) (n : ℕ) : 1/N^n ≤ 1 := by
  have n1 : 1 ≤ N := by linarith only [big]
  exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ n1)).trans one_div_one.le

theorem negligible_bad (big : 32 ≤ N) : 1/N^100 ≤ 1/N^40 := by
  have n1 : 1 ≤ N := by linarith only [big]
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le n1) 40)
    (pow_le_pow_right₀ n1 (by decide))

theorem grid (big : 32 ≤ N) : N^9 * (16*(1/N^12)) ≤ 1 := by
  have np : 0 < N := by linarith only [big]
  have aux : 16 ≤ N^3 := by
    exact (show 16 ≤ N from by linarith only [big]).trans
      (le_self_pow₀ (by linarith only [big]) (by decide))
  rw [mul_one_div,← mul_div_assoc,div_le_iff₀ (pow_pos np 12),one_mul,
    show (12:ℕ) = 9+3 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_left aux (pow_pos np _).le

theorem combine (big : 32 ≤ N) : 1/N^9 + 1/N^9 ≤ 1/N^8 := by
  have np : 0 < N := by linarith only [big]
  rw [← add_div,div_le_div_iff₀ (pow_pos np 9) (pow_pos np 8),one_mul,pow_succ N 8,
    mul_comm (1+1)]
  exact mul_le_mul_of_nonneg_left (by linarith only [big]) (pow_pos np _).le

theorem risk (big : 32 ≤ N) (x : ℝ) (le : (1/N^12)^2*x ≤ 26*(1/N^40)) :
    x ≤ 1/N^9 := by
  have np : 0 < N := by linarith only [big]
  have aux : 26 ≤ N^7 := by
    exact (show 26 ≤ N from by linarith only [big]).trans
      (le_self_pow₀ (by linarith only [big]) (by decide))
  apply le_of_mul_le_mul_left (le.trans ?_) (pow_pos (one_div_pos.mpr (pow_pos np 12)) 2)
  rw [mul_one_div,div_pow,one_pow,← pow_mul,one_div_mul_one_div,← pow_add]
  rw [div_le_div_iff₀ (pow_pos np 40) (pow_pos np _),one_mul,
    show (40:ℕ) = 7 + (12*2+9) from rfl,pow_add N 7]
  exact mul_le_mul_of_nonneg_right aux (pow_pos np _).le

theorem tiny_distortion (big : 10^30 ≤ k) (nb : k^1000 ≤ N) {a b : ℝ}
    (close : |a-b| ≤ 1/N^100) : |a-b| * (8*k^80) ≤ 1/N^40 := by
  have kn : 1 ≤ k := by linarith only [big]
  have n1 : 1 ≤ N := by linarith only [n_large big nb]
  have np : 0 < N := zero_lt_one.trans_le n1
  have aux : 8*k^80 ≤ N^60 := by
    calc
      _ ≤ k^81 := by
        rw [pow_succ k 80,mul_comm 8]
        exact mul_le_mul_of_nonneg_left (by linarith only [big])
          (pow_pos (zero_lt_one.trans_le kn) _).le
      _ ≤ k^1000 := pow_le_pow_right₀ kn (by decide)
      _ ≤ N := nb
      _ ≤ _ := le_self_pow₀ n1 (by decide)
  refine (mul_le_mul_of_nonneg_right close (by positivity : 0 ≤ 8*k^80)).trans ?_
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (pow_pos np _) (pow_pos np _),
    one_mul,show (100:ℕ) = 60+40 from rfl,pow_add N 60]
  exact mul_le_mul_of_nonneg_right aux (pow_pos np _).le

end BabaiDiameter.LogLog.Packing.Balance
