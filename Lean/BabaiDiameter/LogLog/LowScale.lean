import BabaiDiameter.LogLog.LowFrame

/-! A logarithmic horizon t controls the compression window. The
integer L is also the parameter for local soluble depth. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

def X (t : ℝ) := (rounded (t/10^150):ℝ)
def L (t : ℝ) := rounded (t/10^220)
def Q (t : ℝ) := radiusScale Mother.k (X t)
@[irreducible] def extent (t : ℝ) := (L t:ℝ)^(10^120:ℕ)

theorem xp (t : ℝ) : 0 < X t := rounded_pos _
theorem lp (t : ℝ) : 0 < (L t:ℝ) := rounded_pos _
theorem xl (t : ℝ) : t/10^150 ≤ log (X t) := rounded_lo _
theorem ll (t : ℝ) : t/10^220 ≤ log (L t) := rounded_lo _

structure Span (s : Scales) (t : ℝ) : Prop where
  large : 10^600 ≤ s.q
  low : s.J ≤ t
  high : t ≤ s.Z

namespace Span
variable (u : Span s t)
include u

theorem room : 10^250*s.ℓ ≤ t := by
  have le := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
    (by decide : 250 ≤ 600)).trans u.large
  exact (mul_le_mul_of_nonneg_right (le.trans (le_self_pow₀ s.q1 (by decide)))
    s.ℓp.le).trans (s.Jlo.trans u.low)

theorem land : 10^250 ≤ t :=
  (le_mul_of_one_le_right (by positivity) s.ℓ1).trans u.room

theorem pos : 0 < t := s.Jp.trans_le u.low

theorem xh : log (X t) ≤ 2*(t/10^150) :=
  rounded_double (by linarith only [u.land])

theorem lh : log (L t) ≤ 2*(t/10^220) :=
  rounded_double (by linarith only [u.land])

theorem vast : 10^250*10^150 ≤ t :=
  (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (by decide : 150 ≤ 600)).trans (u.large.trans s.q_le)) (by positivity)).trans u.room

theorem lob : 10^150 ≤ (L t:ℝ) := by
  linarith only [u.vast,ll t,log_le_sub_one_of_pos (lp t)]

theorem Lp : 1 ≤ (L t:ℝ) := by linarith only [u.lob]

theorem domain : 1 ≤ extent t := by unfold extent; exact one_le_pow₀ u.Lp

set_option maxRecDepth 4096 in
theorem regime : Regime Mother.k (X t) := by
  rw [Mother.k_eq]
  exact ⟨by norm_num,by linarith only [u.vast,xl t],
    (log_nonneg_iff (xp t)).mp (by linarith only [u.pos,xl t])⟩

theorem pay : 1000*(L t:ℝ)^2 ≤ X t := by
  have p := lp t
  rw [← log_le_log_iff (by positivity) (xp t),log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [u.lh,xl t,u.land,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]

theorem ambient (x : Stage s) : log (Fintype.card x.f.Q) ≤ exp (X t) := by
  rw [← Nat.card_eq_fintype_card]
  apply (x.f.volume.trans s.XY).trans
  rw [← log_le_iff_le_exp s.Yp,s.logY]
  apply (mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])).trans
  rw [← log_le_log_iff s.Wp (xp t),s.logW]
  linarith only [u.room,xl t,s.ℓp]

theorem depth_size : s.P ≤ 2^(L t) := by
  have dim : 2*log s.P ≤ L t := by
    have cp := s.Wp.trans_le s.W_le_logP
    rw [← log_le_log_iff (by positivity) (lp _),log_mul (by norm_num) cp.ne']
    linarith only [s.loglogP_upper,ll t,u.room,s.ℓ_large,log_two_lt_d9]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff s.Pp (by positivity),log_pow]
  linarith only [dim,mul_le_mul_of_nonneg_left log_two_gt_d9.le (lp t).le,(lp t)]

theorem slide : log (extent t) ≤ 10^120*(2*(t/10^220)) := by
  unfold extent
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left u.lh (by positivity)

theorem scale : extent t ≤ Q t := by
  have h : log (extent t) ≤ Mother.k * log (X t) := by
    rw [Mother.k_eq]
    linarith only [u.slide,xl t,u.pos]
  exact (log_le_iff_le_exp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) u.domain)).mp h

theorem q1 : 1 ≤ Q t := u.domain.trans u.scale

theorem scope : (Q t)^3000 * extent t ≤ exp t := by
  apply (mul_le_mul_of_nonneg_left u.scale (pow_nonneg (zero_le_one.trans u.q1) 3000)).trans
  rw [← pow_succ,Q,radiusScale,← exp_nat_mul,exp_le_exp,Mother.k_eq]
  push_cast
  linarith only [u.xh,u.pos]

theorem within : extent t ≤ exp t :=
  (le_mul_of_one_le_left (zero_le_one.trans u.domain) (one_le_pow₀ u.q1)).trans u.scope

theorem le_exp : (s.R:ℝ) ≤ exp t := (log_le_iff_le_exp s.Rp).mp u.low

theorem low_log : s.q*s.ℓ + t/s.ℓ ≤ log (L t) := by
  have q : 10^230 ≤ s.q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide)).trans u.large
  have h : 10^230*(s.q*s.ℓ) ≤ t := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q s.qp.le) s.ℓp.le).trans
      (by rw [← pow_two]; exact s.Jlo.trans u.low)
  have a := div_le_div_of_nonneg_left u.pos.le (by positivity) (q.trans s.q_le)
  linarith only [h,a,ll t,u.pos]

end Span
end Low
end BabaiDiameter.LogLog
