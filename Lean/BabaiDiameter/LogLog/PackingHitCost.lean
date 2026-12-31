import BabaiDiameter.LogLog.PackingHitEstimate

/-! The sampling and prediction thresholds leave room to sum both sources of error. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {B n : ℝ}

private theorem cancel {x : ℝ} (nz : x ≠ 0) (y c : ℝ) :
    c / (x*y) / (1/x) = c/y := by
  rw [one_div,div_inv_eq_mul,← div_div,div_right_comm,div_mul_cancel₀ _ nz]

set_option maxRecDepth 4096 in
theorem list_cost (large : 10^30 ≤ B) :
    1/(1/B^100) * (1/B^200) = 1/B^100 := by
  have p : 0 < B := by linarith only [large]
  rw [div_mul_eq_mul_div,one_mul,show (200:ℕ) = 100+100 from rfl,pow_add]
  exact cancel (pow_pos p 100).ne' (B^100) 1

set_option maxRecDepth 4096 in
theorem cost (large : 10^30 ≤ B) :
    error (1/B^100) (1/B^200) (1/B^10) ≤ 4/B^8 := by
  have big : 1 ≤ B := by linarith only [large]
  have p : 0 < B := zero_lt_one.trans_le big
  have c (i : ℕ) (x : ℝ) :
      x / B^(30+i) / (1/B^30) = x/B^i := by
    rw [pow_add]
    exact cancel (pow_pos p 30).ne' _ _
  rw [error,list_cost large,div_pow,one_pow,← pow_mul,add_div,
    ← mul_div_assoc,mul_one]
  change 1 / B^(30+70) / (1/B^30) + 3 / B^(30+70) / (1/B^30) / (1/B^30) ≤ _
  rw [c 70 1,c 70 3,show (70:ℕ) = 30+40 from rfl,c 40 3]
  have aux {i : ℕ} (hi : 8 ≤ i) (x : ℝ) (hx : 0 ≤ x) :
      x/B^i ≤ x/B^8 :=
    div_le_div_of_nonneg_left hx (pow_pos p 8) (pow_le_pow_right₀ big hi)
  calc
    _ ≤ 1/B^8 + 3/B^8 := add_le_add (aux (by decide) 1 zero_le_one) (aux (by decide) 3 (by norm_num))
    _ = _ := by rw [← add_div]; norm_num

theorem absorb (large : 10^30 ≤ B) (nn : 0 ≤ n) :
    2 * (n/B^8) + n * (4/B^8) ≤ n/B^6 := by
  have p : 0 < B := by linarith only [large]
  have b : 6 ≤ B^2 := by nlinarith only [large]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,show (8:ℕ) = 6+2 from rfl,pow_add,
    ← div_div,div_le_iff₀ (pow_pos p 2),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (pow_pos p 6).le
  linarith only [mul_le_mul_of_nonneg_left b nn]

end BabaiDiameter.LogLog.Packing.Hit
