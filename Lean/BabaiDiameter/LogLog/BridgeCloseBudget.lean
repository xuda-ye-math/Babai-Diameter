import BabaiDiameter.LogLog.BridgeActive
import BabaiDiameter.LogLog.RecordsStart

/-! Entropy retained by the conjugacy tests and by a descent with a certificate. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

def quota (x : Stage s) := x.base/(4*(s.count:ℝ)^2)

theorem countP (s : Scales) : 0 < (s.count:ℝ) := Nat.cast_pos.mpr s.count_pos

theorem baseP (st : x.Stalled cut s.count) : 0 < x.base :=
  (s.Jp.trans_le st.big).trans_le x.base_lower

theorem quota_start (st : x.Stalled cut s.count) :
    quota x / s.count ≤ x.base/(2*(s.count:ℝ)) := by
  have cp := countP s
  have hi := one_le_pow₀ (Nat.one_le_cast.mpr s.count_pos : (1:ℝ) ≤ s.count) (n := 2)
  rw [quota,div_div]
  exact div_le_div_of_nonneg_left (baseP st).le (by positivity)
    (by linarith only [cp,mul_le_mul_of_nonneg_right hi cp.le])

theorem quota_limit {b : ℝ} (test : x.base ≤ 2*s.count*b) :
    quota x ≤ b/(2*(s.count:ℝ)) := by
  have cp := countP s
  rw [quota,show 4*(s.count:ℝ)^2 = (2*s.count)*(2*s.count) by ring,←div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀' (by positivity)).mpr test) (by positivity)

theorem quota_retain :
    x.b/(4*(s.count:ℝ)^3) ≤ quota x / s.count := by
  rw [quota,div_div,mul_assoc,pow_succ (s.count:ℝ) 2]
  exact div_le_div_of_nonneg_right x.base_lower (by positivity)

theorem quota_large (w : World s) (big : s.bStar ≤ x.base) : s.W^6 ≤ quota x := by
  have cp := countP s
  have hl : s.W^11 ≤ s.W^s.q := by
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le s.W1 (by norm_num; linarith only [s.large])
  have low : 4 ≤ log 2*s.W := by
    have hp : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [s.W_large,mul_le_mul_of_nonneg_right hp s.Wp.le]
  apply (le_div_iff₀ (by positivity : 0 < 4*(s.count:ℝ)^2)).mpr
  calc
    s.W^6*(4*(s.count:ℝ)^2) ≤ s.W^6*(4*(s.W^2)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ cp.le w.count_small _) (by norm_num)) (pow_nonneg s.Wp.le _)
    _ = 4*s.W^10 := by ring
    _ ≤ log 2*s.W*s.W^10 := mul_le_mul_of_nonneg_right low (pow_nonneg s.Wp.le _)
    _ = log 2*s.W^11 := by ring
    _ ≤ s.bStar := mul_le_mul_of_nonneg_left hl (log_nonneg (by norm_num))
    _ ≤ x.base := big

theorem quota_loss (a : Active x) (w : World s) (st : x.Stalled cut s.count)
    {b y : ℝ} (test : x.base ≤ 2*s.count*b) (orbit : b ≤ s.count*y) :
    quota x ≤ y - x.base/a.N.R^2 := by
  have cp := countP s
  have step := test.trans (mul_le_mul_of_nonneg_left orbit (by positivity))
  have lim : 2*quota x ≤ y := by
    rw [quota,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [step]
  have loss : x.base / a.N.R^2 ≤ quota x :=
    div_le_div_of_nonneg_left (baseP st).le (by positivity) (a.room w.large).2.2.2.2.2
  linarith only [lim,loss]

theorem room_one (w : World s) :
    (s.R:ℝ)^1200 + (2*(s.count:ℝ)+2+4*s.W^5)*1 ≤ (s.R:ℝ)^1201 := by
  have lo := w.count_small.trans (pow_le_pow_right₀ s.W1 (by decide : 2 ≤ 5))
  have small : 2*(s.count:ℝ)+2+4*s.W^5 ≤ 8*s.W^5 := by
    linarith only [lo,one_le_pow₀ s.W1 (n := 5)]
  have large : 8 ≤ (s.R:ℝ) :=
    (show (8:ℝ) ≤ exp (10^6) by linarith only [add_one_le_exp ((10:ℝ)^6)]).trans (rad_large s)
  have top : s.W^5 ≤ (s.R:ℝ) :=
    (word_room s).trans (rpow_le_self_of_one_le s.R1 (by norm_num))
  have h : 8*s.W^5 ≤ (s.R:ℝ)^1200 :=
    (mul_le_mul large top (pow_nonneg s.Wp.le _) s.Rp.le).trans
      (by rw [←sq]; exact pow_le_pow_right₀ s.R1 (by decide))
  rw [mul_one,pow_succ' (s.R:ℝ) 1200]
  exact (add_le_add le_rfl (small.trans h)).trans
    (by
      rw [←two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [large]) (pow_nonneg s.Rp.le _))

theorem short_at (st : x.Stalled cut s.count) :
    x.balls.sets ((s.R:ℝ)^1200) ⊆ x.f.V.sets s.short :=
  x.short cut st.ready ((pow_le_pow_right₀ s.R1 (by decide : 1200 ≤ 1201)).trans s.U_covers)

theorem short_six (st : x.Stalled cut s.count) :
    x.balls.sets ((s.R:ℝ)^1200) ⊆ x.f.V.sets ((s.P:ℝ)^6) :=
  (short_at st).trans (x.f.V.mono s.short_le_six)

theorem letters_bound (x : Stage s) {l : ℝ} (nn : 0 ≤ l) :
    ball (x.balls.sets 1) l ⊆ x.balls.sets l := by
  simpa only [mul_one] using x.balls.words zero_le_one nn (Finset.Subset.refl (x.balls.sets 1))

theorem starts (x : Stage s) :
    x.balls.sets 1 ⊆ x.balls.sets ((s.R:ℝ)^1200) :=
  x.balls.mono (one_le_pow₀ s.R1)

theorem starts_two (x : Stage s) :
    ball (x.balls.sets 1) 2 ⊆ x.balls.sets ((s.R:ℝ)^1200) :=
  (letters_bound x (by norm_num)).trans (x.balls.mono
    ((show 2 ≤ (s.R:ℝ) by linarith only [rad_four s]).trans (le_self_pow₀ s.R1 (by decide))))

end BabaiDiameter.LogLog.Bridge.Active
