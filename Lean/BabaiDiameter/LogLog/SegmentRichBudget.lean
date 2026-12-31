import BabaiDiameter.LogLog.SegmentRichLength

/-! The trace error and the intertwining error fit the separation gap. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Rich

variable {s : Scales} {x : Stage s}

theorem high (w : World s) : exp 600 ≤ (s.R:ℝ) := by
  rw [← le_log_iff_exp_le s.Rp]
  exact (by norm_num : (600:ℝ) ≤ 10^12).trans (log_size w)

theorem dimension (a : Segment x) (w : World s) :
    (Fintype.card a.I:ℝ) ≤ (s.R:ℝ)*x.base :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) s.J1).trans
    (a.rank.trans (mul_le_mul_of_nonneg_right (high w) a.bp.le))

theorem trace_bound (a : Segment x) (w : World s) {n : ℕ}
    (h : (32:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ)) (decay : (s.R:ℝ)^220 ≤ (2:ℝ)^(2^n:ℕ))
    {z : ℝ} (zn : 0 ≤ z) (cost : z ≤ 4*ν x) :
    (Fintype.card a.I:ℝ)/(2:ℝ)^(2^n:ℕ) + (32:ℝ)^n*z ≤ 5*x.base/(s.R:ℝ)^199 := by
  have p := s.Rp
  have b := a.bp
  have de : (s.R:ℝ)^200 ≤ (2:ℝ)^(2^n:ℕ) :=
    (pow_le_pow_right₀ s.R1 (by decide : 200 ≤ 220)).trans decay
  have main : (Fintype.card a.I:ℝ)/(2:ℝ)^(2^n:ℕ) ≤ x.base/(s.R:ℝ)^199 := by
    apply (div_le_div_of_nonneg_right (dimension a w) (by positivity : 0 ≤ (2:ℝ)^(2^n:ℕ))).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) de).trans_eq
    rw [show (200:ℕ) = 199+1 by decide,pow_succ']
    exact mul_div_mul_left _ _ p.ne'
  have err := mul_le_mul (coarse h) cost zn p.le
  have bound : (s.R:ℝ)*(4*ν x) = 4*x.base/(s.R:ℝ)^199 := by
    unfold ν
    rw [← mul_div_assoc,← mul_div_assoc,show (200:ℕ) = 199+1 by decide,pow_succ']
    exact mul_div_mul_left _ _ p.ne'
  rw [bound] at err
  exact (add_le_add main err).trans_eq (by ring)

theorem scalar {R b : ℝ} (big : 20 ≤ R) (p : 0 < b) :
    R*(10*√b/R^250) + √(5*b/R^199) ≤ √b/R^90 := by
  have r : 1 ≤ R := by linarith only [big]
  have rp := zero_lt_one.trans_le r
  have u : R*(10*√b/R^250) ≤ √b/R^90/2 := by
    have cap : 20 ≤ R^159 := big.trans (le_self_pow₀ r (by decide))
    rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity),
      show (250:ℕ) = 91+159 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ √b*R^91)]
  have v : √(5*b/R^199) ≤ √b/R^90/2 := by
    have cap : 20 ≤ R^19 := big.trans (le_self_pow₀ r (by decide))
    rw [div_div (√b),sqrt_le_iff,div_pow,sq_sqrt p.le,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact ⟨by positivity,by
      linarith only [mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ b*R^180)]⟩
  linarith only [u,v]

theorem budget (a : Segment x) (w : World s) {n : ℕ}
    (h : (32:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ)) (decay : (s.R:ℝ)^220 ≤ (2:ℝ)^(2^n:ℕ))
    {z : ℝ} (zn : 0 ≤ z) (cost : z ≤ 4*ν x) :
    (8:ℝ)^n*(10*√x.base/(s.R:ℝ)^250) +
      √((Fintype.card a.I:ℝ)/(2:ℝ)^(2^n:ℕ) + (32:ℝ)^n*z) ≤ √x.base/(s.R:ℝ)^90 := by
  have r : 20 ≤ (s.R:ℝ) := by linarith only [high w,add_one_le_exp 600]
  have le := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (8:ℝ) ≤ 32) n).trans
    (coarse h)
  apply le_trans _ (scalar r a.bp)
  exact add_le_add (mul_le_mul_of_nonneg_right le (by positivity))
    (sqrt_le_sqrt (trace_bound a w h decay zn cost))

end Rich
end BabaiDiameter.LogLog.Bridge.Segment
