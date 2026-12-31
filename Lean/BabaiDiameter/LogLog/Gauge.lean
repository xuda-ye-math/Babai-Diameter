import BabaiDiameter.LogLog.Scale

/-! A prefix potential which also pays one unit for every transition.
The small-table indicator pays for enlargements. Logarithmic width pays
for reductions. The only remaining positive charges are at strict steps. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog
open Real

structure Reading where
  r : ℝ
  b : ℝ
  w : ℝ
  δ : ℝ
  rp : 0 < r
  blo : log 2 ≤ b
  wlo : 1 ≤ w
  δlo : 0 ≤ δ

namespace Reading
variable (x : Reading)

theorem bp : 0 < x.b := lt_of_lt_of_le (log_pos (by norm_num)) x.blo
theorem wp : 0 < x.w := lt_of_lt_of_le zero_lt_one x.wlo

def level := log x.b - log (log 2)

theorem level_nonneg : 0 ≤ x.level :=
  sub_nonneg.mpr (log_le_log (log_pos (by norm_num)) x.blo)

def loss (y : Reading) : ℝ := max (log x.b - log y.b) 0

def Ready (U P : ℝ) : Prop := max (x.r * U) 1 + 2 * x.δ ≤ P ^ 2

theorem Ready.query {U P : ℝ} (h : x.Ready U P) : x.r * U + 2 * x.δ ≤ P ^ 2 :=
  (add_le_add_left (le_max_left _ _) _).trans h

theorem Ready.unit {U P : ℝ} (h : x.Ready U P) : 1 + 2 * x.δ ≤ P ^ 2 :=
  (add_le_add_left (le_max_right _ _) _).trans h

end Reading

structure Gauge where
  J : ℝ
  F : ℝ
  jlo : 1 ≤ J
  flo : 0 ≤ F

namespace Gauge

variable (g : Gauge) (x y : Reading)

def price : ℝ := 10000000 * g.J

theorem price_pos : 0 < g.price := by unfold price; linarith only [g.jlo]

def reserve (x : Reading) : ℝ := if x.b < g.J then g.J + 1 else 0

def value (x : Reading) : ℝ :=
  log x.r - g.price * x.level + g.F * log x.w + g.reserve x

def Pays (x y : Reading) (c : ℝ) : Prop :=
  g.value y + 1 ≤ g.value x + g.price * c

theorem reserve_range : 0 ≤ g.reserve x ∧ g.reserve x ≤ g.J + 1 := by
  unfold reserve
  split <;> constructor <;> linarith only [g.jlo]

theorem initial {M : ℝ} (h : x.r = 1) (hw : x.w ≤ M) :
    g.value x ≤ g.F * log M + (g.J + 1) := by
  unfold value
  rw [h,log_one]
  linarith only [(g.reserve_range x).2,
    mul_nonneg g.price_pos.le x.level_nonneg,
    mul_le_mul_of_nonneg_left (log_le_log x.wp hw) g.flo]

theorem radius {L : ℝ} (h : x.level ≤ L) : log x.r ≤ g.value x + g.price * L := by
  unfold value
  linarith only [(g.reserve_range x).1,mul_le_mul_of_nonneg_left h g.price_pos.le,
    mul_nonneg g.flo (log_nonneg x.wlo)]

theorem enlargement (h : x.b < g.J) (h' : g.J ≤ y.b) (wr : y.w ≤ x.w)
    (t : log y.r - log x.r ≤ g.J) : g.Pays x y 0 := by
  have inc := mul_le_mul_of_nonneg_left (log_le_log x.bp (h.le.trans h')) g.price_pos.le
  unfold Pays value reserve Reading.level
  rw [ite_eq_left h,ite_eq_right (not_lt.mpr h')]
  linarith only [inc,t,mul_le_mul_of_nonneg_left (log_le_log y.wp wr) g.flo]

theorem growth (h : g.J ≤ x.b) (inc : x.b ≤ y.b) (wr : y.w ≤ x.w)
    (t : log y.r - log x.r + 1 ≤ g.price * (log y.b - log x.b)) : g.Pays x y 0 := by
  unfold Pays value reserve Reading.level
  rw [ite_eq_right (not_lt.mpr h),ite_eq_right (not_lt.mpr (h.trans inc))]
  linarith only [t,mul_le_mul_of_nonneg_left (log_le_log y.wp wr) g.flo]

theorem fixed_growth (h : g.J ≤ x.b) (wr : y.w ≤ x.w)
    (t : log y.r - log x.r ≤ 1201 * g.J) (b : 1.001 * x.b ≤ y.b) : g.Pays x y 0 := by
  have k : 0.0005 ≤ log 1.001 := by
    have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1.001:ℝ)⁻¹)
    rw [log_inv] at a
    norm_num at a ⊢
    linarith
  have inc := log_le_log (mul_pos (by norm_num) x.bp) b
  rw [log_mul (by norm_num) x.bp.ne'] at inc
  apply g.growth x y h (by linarith [x.bp]) wr
  have v := mul_le_mul_of_nonneg_left
    (by linarith only [inc,k] : 0.0005 ≤ log y.b - log x.b) g.price_pos.le
  unfold price at v ⊢
  linarith only [t,v,g.jlo]

theorem variable_growth {s : ℝ} (h : g.J ≤ x.b) (wr : y.w ≤ x.w)
    (t : g.J ≤ log y.r - log x.r) (slo : 0 < s) (shi : s ≤ g.J)
    (b : x.b * (y.r / x.r) ^ (1 / s) ≤ y.b) : g.Pays x y 0 := by
  have pos := div_pos y.rp x.rp
  have inc := log_le_log (mul_pos x.bp (rpow_pos_of_pos pos _)) b
  rw [log_mul x.bp.ne' (rpow_pos_of_pos pos _).ne',log_rpow pos,log_div y.rp.ne' x.rp.ne',
      one_div,inv_mul_eq_div] at inc
  have le := (div_le_iff₀ slo).mp (le_sub_iff_add_le'.mpr inc)
  have up : 0 ≤ log y.b - log x.b := by
    apply nonneg_of_mul_nonneg_left _ slo
    linarith only [g.jlo,t,le]
  apply g.growth x y h ((log_le_log_iff x.bp y.bp).mp (sub_nonneg.mp up)) wr
  have u := mul_le_mul_of_nonneg_left shi up
  unfold price
  linarith only [u,le,g.jlo,t]

theorem strict (wr : y.w ≤ x.w) (t : log y.r - log x.r ≤ 1201 * g.J) :
    g.Pays x y (1 + x.loss y) := by
  have v := mul_le_mul_of_nonneg_left (show log x.b - log y.b ≤ x.loss y from le_max_left ..)
    g.price_pos.le
  have wf := mul_le_mul_of_nonneg_left (log_le_log y.wp wr) g.flo
  unfold Pays value Reading.level
  have pr : 1201 * g.J + (g.J+1) + 1 ≤ g.price := by unfold price; linarith only [g.jlo]
  linarith only [v,t,pr,wf,(g.reserve_range x).1,(g.reserve_range y).2]

theorem reduce_width {Z D : ℝ} (wr : 2 * y.w ≤ x.w) (b : x.level ≤ D)
    (t : log y.r - log x.r ≤ Z)
    (pay : Z + g.price * D + (g.J + 1) + 1 ≤ g.F * log 2) : g.Pays x y 0 := by
  have w := log_le_log (mul_pos (by norm_num) y.wp) wr
  rw [log_mul (by norm_num) y.wp.ne'] at w
  unfold Pays value
  linarith only [pay,t,(g.reserve_range x).1,(g.reserve_range y).2,
    mul_le_mul_of_nonneg_left w g.flo,mul_nonneg g.price_pos.le y.level_nonneg,
    mul_le_mul_of_nonneg_left b g.price_pos.le]

theorem contraction {z : ℝ} (wr : y.w ≤ x.w)
    (b : log x.b - log y.b ≤ z)
    (t : log y.r - log x.r + g.price * z + (g.J + 1) + 1 ≤ 0) : g.Pays x y 0 := by
  unfold Pays value Reading.level
  linarith only [t,(g.reserve_range x).1,(g.reserve_range y).2,
    mul_le_mul_of_nonneg_left (log_le_log y.wp wr) g.flo,
    mul_le_mul_of_nonneg_left b g.price_pos.le]

end Gauge
end BabaiDiameter.LogLog
