import Shared.LinearAlgebra.Binomial
import BabaiDiameter.Tensor.Gram

/-! The binomial gain at a degree proportional to the squared coherence. -/
set_option autoImplicit false
namespace BabaiDiameter.Tensor
open Matrix Finset Real
open scoped ComplexConjugate Classical
variable {I J : Type*} [Fintype I] [Fintype J] {n d : ℕ} {z t Y : ℝ} {K : Matrix J J ℂ}

theorem gain (hn : 0 < n) (z0 : 0 ≤ z) (small : z ≤ 1/10) (lo : 20*d*z^2 ≤ n) :
    ((d+n-1).choose n:ℝ)*(z^2)^n ≤ 1/2 := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have t : ((d+n-1:ℕ):ℝ) ≤ (d:ℝ)+n := by exact_mod_cast Nat.sub_le (d+n) 1
  apply (mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow (d+n-1) n)
    (by positivity : 0 ≤ (z^2)^n)).trans
  rw [← mul_pow]
  have up : exp 1 * (↑(d+n-1:ℕ):ℝ) / n * z^2 ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    have le := mul_le_mul exp_one_lt_three.le t (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg z),lo,p,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 small 2) p.le]
  exact (pow_le_pow_left₀ (by positivity) up n).trans (pow_le_of_le_one (by norm_num)
    (by norm_num) hn.ne')

theorem high (hn : 0 < n) (cap : (d+n:ℕ) ≤ Y^2) {k : ℕ} (pk : 0 < k)
    (h : (k:ℝ) ≤ 2 * (d+n-1).choose n) (y : 2 ≤ Y) :
    log k ≤ 3*n*log Y := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < Y := by linarith
  have b : ((d+n-1:ℕ):ℝ) ≤ Y^2 := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans cap
  have l : ((d+n-1).choose n:ℝ) ≤ (Y^2)^n := by
    apply (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans
    rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) b _
  have a := log_le_log (Nat.cast_pos.mpr pk) (h.trans (mul_le_mul_of_nonneg_left l (by norm_num)))
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow,Nat.cast_ofNat] at a
  linarith only [a,log_le_log (by norm_num) y,
    mul_le_mul_of_nonneg_right p (log_nonneg (by linarith : 1 ≤ Y))]

end BabaiDiameter.Tensor
