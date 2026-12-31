import BabaiDiameter.LogLog.Parameters
import BabaiDiameter.LogLog.Termination

/-! Payment for width and drift at the actual rounded scales. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Scales
open Real
variable (s : Scales)

def Z : ℝ := s.W ^ (0.95:ℝ)
def fee : ℝ := 10^8 * s.J * (s.q * s.ℓ + s.Z)
def H : ℝ := 10^9 * s.q * s.J * s.W

theorem Z1 : 1 ≤ s.Z := one_le_rpow s.W1 (by norm_num)
theorem Zp : 0 < s.Z := zero_lt_one.trans_le s.Z1
theorem fp : 0 < s.fee := by
  have := s.Zp
  have := s.ℓp
  have := s.qp
  have := s.Jp
  unfold fee
  positivity
theorem Hp : 0 < s.H := by
  have := s.Wp
  have := s.Jp
  have := s.qp
  unfold H
  positivity

def gauge : Gauge := ⟨s.J,s.fee,s.J1,s.fp.le⟩

theorem Zell : s.Z * s.ℓ ≤ s.W := by
  have le : s.ℓ ≤ s.W ^ (0.05:ℝ) := by
    have h := rpow_le_rpow (pow_nonneg s.ℓp.le 20) (s.ℓpow (n:=20) (by decide))
      (by norm_num : (0:ℝ) ≤ 0.05)
    rwa [← rpow_natCast_mul s.ℓp.le,show ((20:ℕ):ℝ) * 0.05 = 1 by norm_num,rpow_one] at h
  refine (mul_le_mul_of_nonneg_left le s.Zp.le).trans ?_
  unfold Z
  rw [← rpow_add s.Wp,show (0.95:ℝ)+0.05=1 by norm_num,rpow_one]

theorem fee_cost {M : ℝ} (hm : log M ≤ 2 * s.ℓ) :
    s.fee * log M ≤ 4 * 10^8 * s.J * s.W := by
  have base : (s.q * s.ℓ + s.Z) * s.ℓ ≤ 2 * s.W := by
    linarith only [s.Zell,mul_le_mul_of_nonneg_right s.q_le (sq_nonneg s.ℓ),
      s.ℓpow (n:=3) (by decide)]
  refine (mul_le_mul_of_nonneg_left hm s.fp.le).trans ?_
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left base s.Jp.le]

theorem covers_drop : 2*s.Z + s.gauge.price * (s.q*s.ℓ) + (s.gauge.J + 1) + 1 ≤
    s.gauge.F * log 2 := by
  have v1 := le_mul_of_one_le_left s.Zp.le s.J1
  have v2 := le_mul_of_one_le_right s.Jp.le s.Z1
  have v3 := mul_nonneg s.Jp.le (mul_nonneg s.qp.le s.ℓp.le)
  change 2*s.Z + 10000000 * s.J * (s.q*s.ℓ) + (s.J + 1) + 1 ≤ s.fee * log 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (0.5:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) s.fp.le)
  unfold fee
  linarith only [v1,v2,v3,s.J1]

theorem price_cap {M K : ℝ} (hm : log M ≤ 2*s.ℓ) (hk : K ≤ s.q*s.W) :
    s.gauge.F * log M + (s.gauge.J+1) + s.gauge.price * (K + 2*s.W) ≤ s.H := by
  have x := le_mul_of_one_le_left s.Wp.le s.q1
  have y := le_mul_of_one_le_right s.Jp.le s.W1
  change s.fee * log M + (s.J+1) + 10000000*s.J * (K+2*s.W) ≤ s.H
  unfold H
  linarith only [s.J1, y, s.fee_cost hm, mul_le_mul_of_nonneg_left x s.Jp.le,
    mul_le_mul_of_nonneg_left hk s.Jp.le]

theorem room : 5 * exp s.H * s.U ≤ (s.P : ℝ) ^ 2 := by
  have f : 1 ≤ s.W * s.ℓ := one_le_mul_of_one_le_of_one_le s.W1 s.ℓ1
  have u : 1 ≤ s.q ^ 3 := one_le_pow₀ s.q1
  have h : 10^10 ≤ s.q ^ 3 := s.large.trans (le_self_pow₀ s.q1 (by decide))
  have p := mul_le_mul_of_nonneg_right h (mul_nonneg (zero_le_one.trans u) (zero_le_one.trans f))
  have u' := le_mul_of_one_le_left (zero_le_one.trans f) u
  have b : 0 ≤ 10^9*s.q*s.W := by have := s.qp; have := s.Wp; positivity
  rw [← log_le_log_iff (mul_pos (mul_pos (by norm_num) (exp_pos _)) s.Up)
    (pow_pos s.Pp _),log_mul (by positivity) s.Up.ne',log_mul (by norm_num) (exp_pos _).ne',
    log_exp,log_pow,Nat.cast_ofNat]
  unfold H
  linarith only [log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num),s.Uhi,p,u',f,s.Plo,
    mul_le_mul_of_nonneg_left s.Jhi b]

theorem contract_pay {M : ℝ} (hm : 0 < M) (hi : log M ≤ 2*s.ℓ) :
    (1/3-(s.m:ℝ))*s.J + s.gauge.price * log (2*M) + (s.gauge.J + 1) + 1 ≤ 0 := by
  have v : log (2*M) ≤ 3*s.ℓ := by
    rw [log_mul (by norm_num) hm.ne']
    linarith only [hi,log_two_lt_d9,s.ℓ1]
  change (1/3-(s.m:ℝ))*s.J + 10000000*s.J * log (2*M) + (s.J+1)+1 ≤ 0
  have b : 10^10 * s.ℓ ≤ s.m :=
    (mul_le_mul_of_nonneg_right s.large s.ℓp.le).trans (by rw [mul_comm]; exact s.mlo)
  linarith only [mul_le_mul_of_nonneg_left b s.Jp.le,
    mul_le_mul_of_nonneg_left v s.Jp.le,le_mul_of_one_le_right s.Jp.le s.ℓ1,s.J1]

theorem R_powers {c : ℝ} (hc : 0 ≤ c) (lim : 2*c ≤ s.ℓ) :
    (s.R : ℝ)^c ≤ s.U := by
  rw [← log_le_log_iff (rpow_pos_of_pos s.Rp _) s.Up,log_rpow s.Rp]
  apply (mul_le_mul_of_nonneg_left s.Jhi hc).trans
  apply le_trans _ s.Ulo
  have h : 2*c*s.q^2 ≤ s.W := (mul_le_mul lim s.q2 (sq_nonneg _) s.ℓp.le).trans
    (by rw [← sq]; exact s.ℓpow (by decide))
  linarith only [mul_le_mul_of_nonneg_right h s.ℓp.le]

theorem U_covers : (s.R : ℝ)^1201 ≤ s.U := by
  rw [← rpow_natCast]
  exact s.R_powers (by positivity) (by push_cast; linarith [s.large,s.q_le])

end BabaiDiameter.LogLog.Scales
