import BabaiDiameter.LogLog.SegmentPaleScale

/-! Compare the two sources of displacement with the separation threshold. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Pale

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable {b R d m z Q l : ℝ}

theorem trace_bound (large : 1000 ≤ R) (bp : 0 ≤ b) (dim : d ≤ R*b)
    (decay : R^200 ≤ Q) (mp : 0 ≤ m) (mu : m ≤ R) (trace : z ≤ 4*(b/R^200)) :
    Real.sqrt (4*d/Q+100*m*z) ≤ Real.sqrt b/R^91 := by
  have rp : 1 ≤ R := by linarith
  have r : 0 < R := zero_lt_one.trans_le rp
  have qp := (pow_pos r _).trans_le decay
  have main : 4*d/Q ≤ 4*(R*b)/R^200 := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dim
      (by norm_num : (0:ℝ) ≤ 4)) qp.le) ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) decay
  have extra : 100*m*z ≤ 100*R*(4*(b/R^200)) :=
    (mul_le_mul_of_nonneg_left trace (by positivity : 0 ≤ 100*m)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mu (by norm_num)) (by positivity))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(add_le_add main extra).trans ?_⟩
  rw [div_pow,Real.sq_sqrt bp,← pow_mul,show (91:ℕ)*2=182 by decide,← mul_div_assoc,← mul_div_assoc,← add_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have room : 404*R^183 ≤ R^200 := by
    calc
      _ ≤ R*R^183 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ rp (by decide)
  linarith only [mul_le_mul_of_nonneg_right room bp]

theorem comparison_error (large : 1000 ≤ R) (b : ℝ) (len : l ≤ R) :
    l*(10*Real.sqrt b/R^250) ≤ Real.sqrt b/R^91 := by
  have rp : 1 ≤ R := by linarith
  have room : 10*R^92 ≤ R^250 := by
    calc
      _ ≤ R*R^92 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ rp (by decide)
  apply (mul_le_mul_of_nonneg_right len (by positivity : 0 ≤ 10*Real.sqrt b/R^250)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right room (Real.sqrt_nonneg b)]

theorem comparison (a : Segment x) (w : World s) {n : ℕ}
    (len : (8:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ)) (decay : (s.R:ℝ)^200 ≤ s.W^(2*n:ℕ))
    (trace : z ≤ 4*ν x) :
    (8:ℝ)^n*(10*Real.sqrt x.base/(s.R:ℝ)^250) +
      Real.sqrt (4*(Fintype.card a.I:ℝ)/s.W^(2*n:ℕ)+100*(s.count:ℝ)*z) ≤
      Real.sqrt x.base/(s.R:ℝ)^90 := by
  have big := mass s
  have m := trace_bound big a.bp.le (rank a) decay (Nat.cast_nonneg _)
    ((count_radius w).trans (Real.rpow_le_self_of_one_le s.R1 (by norm_num))) trace
  have c := comparison_error big x.base
    (len.trans (Real.rpow_le_self_of_one_le s.R1 (by norm_num)))
  refine (add_le_add c m).trans ?_
  rw [← add_div,div_le_div_iff₀ (pow_pos s.Rp _) (pow_pos s.Rp _),pow_succ (s.R:ℝ) 90]
  linarith only [mul_le_mul_of_nonneg_left big
    (mul_nonneg (sqrt_nonneg x.base) (pow_nonneg s.Rp.le 90)),
    mul_nonneg (sqrt_nonneg x.base) (pow_nonneg s.Rp.le 90)]

end Pale
end BabaiDiameter.LogLog.Bridge.Segment
