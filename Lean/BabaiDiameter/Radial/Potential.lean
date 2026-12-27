import BabaiDiameter.Smoothing.Pairing

/-! The radial potential and two scalar inequalities for one martingale step.
A rational majorant of the exponential avoids differentiating a real power. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Real
variable {p s u z a : ℝ}

noncomputable def potential (a s u : ℝ) := exp (a * (log s - 2 * log (s+u)))

theorem potential_pos (a s u : ℝ) : 0 < potential a s u := exp_pos _

theorem log_lower (h : 0 < 1+z) : z/(1+z) ≤ log (1+z) := by
  have t := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at t
  rw [show z/(1+z) = 1 - (1+z)⁻¹ by field_simp; ring]
  linarith only [t]

theorem rational_majorant (ap : 1/2 ≤ a) (hz : 0 < 1+z) (den : 1/2 ≤ 1+(2*a+1)*z) :
    exp (-(2*a)*log (1+z)) ≤ 1-2*a*z+16*a^2*z^2 := by
  have dp : 0 < 1+(2*a+1)*z := by linarith
  have al : 0 < a := by linarith
  apply le_trans (b:=(1+z)/(1+(2*a+1)*z))
  · rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have le := mul_le_mul_of_nonneg_left (log_lower hz) (show 0 ≤ 2*a by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((add_le_add_left le (1:ℝ)).trans (add_one_le_exp _)) (div_pos hz dp).le)
    rw [div_mul_eq_mul_div,le_div_iff₀ dp,one_mul,mul_add,mul_one,← mul_assoc,
      mul_comm (1+z),mul_assoc, mul_div_cancel₀ _ hz.ne']
    exact le_of_eq (by ring)
  · rw [div_le_iff₀ dp]
    have b : 2*a*(2*a+1) ≤ 8*a^2 := by linarith only [mul_le_mul_of_nonneg_left ap al.le]
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg z),
      mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ a^2*z^2)]

theorem step_factor (pp : 128 ≤ p) (small : |z| ≤ 1/(128*p)) :
    exp (-(2*(p/256))*log (1+z)) ≤
      1 - 2*(p/256)*z + 16*(p/256)^2*z^2 := by
  have hp : 0 < p := by linarith
  have l := (abs_le.mp small).1
  have low : -(1:ℝ)/128 ≤ z := by
    rw [neg_div]
    exact le_trans (neg_le_neg (one_div_le_one_div_of_le (by norm_num) (by linarith : 128 ≤ 128*p))) l
  apply rational_majorant (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*(p/256)+1)
  have h2 : (2*(p/256)+1) * (1/(128*p)) ≤ 1/2 := by
    field_simp
    linarith
  linarith only [h1,h2]

theorem potential_ratio (sp : 0 < s+u) (hz : 0 < 1+z) (a : ℝ) :
    potential a s (u + (s+u)*z) =
      potential a s u * exp (-(2*a)*log (1+z)) := by
  unfold potential
  rw [← exp_add,show s+(u+(s+u)*z) = (s+u)*(1+z) by ring,log_mul sp.ne' hz.ne']
  congr 1
  ring

theorem time_ratio (ap : 0 ≤ a) (sp : 1 ≤ s) (up : 0 ≤ u) :
    potential a s u * (1 - 2*a/(s+u) + a/(2*s)) ≤ potential a (s+1) u := by
  have ps := zero_lt_one.trans_le sp
  have d : 0 < s+u := by positivity
  have l : 1/(2*s) ≤ log (1+1/s) := by
    apply le_trans _ (log_lower (by positivity : 0 < 1+1/s))
    field_simp
    linarith
  have h : log (1+1/(s+u)) ≤ 1/(s+u) := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+1/(s+u))]
  have le := sub_le_sub l (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  have eq : potential a (s+1) u =
      potential a s u * exp (a*(log (1+1/s) - 2 * log (1+1/(s+u)))) := by
    unfold potential
    rw [← exp_add,show s+1+u=(s+u)*(1+1/(s+u)) by field_simp; ring,
      show s+1=s*(1+1/s) by field_simp,log_mul ps.ne' (by positivity),
      log_mul d.ne' (by positivity)]
    congr 1
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (potential_pos _ _ _).le
  apply le_trans _ (add_one_le_exp _)
  simp only [div_eq_mul_inv] at le ⊢
  linarith only [mul_le_mul_of_nonneg_left le ap]

theorem potential_decreasing (ap : 0 ≤ a) (sp : 0 < s) {v : ℝ} (up : 0 ≤ u) (le : u ≤ v) :
    potential a s v ≤ potential a s u := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (add_le_add_right le s))
      (by norm_num : (0:ℝ) ≤ 2)) _) ap

end BabaiDiameter.Radial
