import BabaiDiameter.LogLog.Counterexample

/-! Finite scale conditions. We choose q = sqrt j and the marked group in
that order. Every finite lower cutoff on q and on ℓ is allowed. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real

def rounded (z : ℝ) : ℕ := ⌈exp z⌉₊

theorem rounded_pos (z : ℝ) : 0 < (rounded z : ℝ) := (exp_pos z).trans_le (Nat.le_ceil _)

theorem rounded_lo (z : ℝ) : z ≤ log (rounded z) :=
  (le_log_iff_exp_le (rounded_pos z)).mpr (Nat.le_ceil _)

theorem rounded_hi {z : ℝ} (hz : 0 ≤ z) : log (rounded z) ≤ z + 1 := by
  apply (log_le_iff_le_exp (rounded_pos z)).mpr
  apply (Nat.ceil_lt_add_one (exp_nonneg _)).le.trans
  rw [exp_add]
  nlinarith [one_le_exp_iff.mpr hz,add_one_le_exp 1]

theorem rounded_double {z : ℝ} (hz : 1 ≤ z) : log (rounded z) ≤ 2 * z :=
  (rounded_hi (zero_le_one.trans hz)).trans (by linarith)

theorem pow_le_exp_of_large {z : ℝ} {n : ℕ} (h : (n+1).factorial ≤ z) : z ^ n ≤ exp z := by
  have p : 0 < ((n+1).factorial : ℝ) := by positivity
  have a := pow_div_factorial_le_exp z (p.le.trans h) (n+1)
  rw [div_le_iff₀ p,pow_succ] at a
  exact (mul_le_mul_iff_left₀ p).mp
    ((mul_le_mul_of_nonneg_left h (pow_nonneg (p.le.trans h) n)).trans a)

structure Scales where
  a : Mark
  q : ℝ
  large : 10^10 ≤ q
  slow : exp (q^4) ≤ a.ℓ
  wide : a.ℓ ^ 1000 ≤ (a.W : ℝ)
  huge : q ^ 10 * (a.W : ℝ) * a.ℓ < log (a.d : ℝ)

theorem large_scales (bad : ¬ IndexedDiameter) (q B : ℝ) (h : 10^10 ≤ q) :
    ∃ s : Scales, s.q = q ∧ B ≤ s.a.ℓ := by
  have qp : 0 < q := by linarith
  obtain ⟨a,lo,d⟩ := choose_large bad
    (max B (max (exp (q^4)) (↑(Nat.factorial 1001)))) (q^10) (by positivity)
  rw [max_lt_iff,max_lt_iff] at lo
  have w := pow_le_exp_of_large (n:=1000) lo.2.2.le
  unfold Mark.ℓ at w
  rw [exp_log a.w_pos] at w
  exact ⟨⟨a,q,h,lo.2.1.le,w,d⟩,rfl,lo.1.le⟩

namespace Scales

variable (s : Scales)

def W : ℝ := s.a.W
def ℓ : ℝ := s.a.ℓ
def P : ℕ := rounded (s.q ^ 6 * s.W * s.ℓ)
def R : ℕ := rounded (s.q ^ 2 * s.ℓ)
def U : ℕ := rounded (s.W * s.ℓ)
def m : ℕ := ⌈s.ℓ * s.q⌉₊
def bStar : ℝ := log 2 * s.W ^ s.q
def J : ℝ := log s.R

theorem q1 : 1 ≤ s.q := by linarith [s.large]
theorem qp : 0 < s.q := zero_lt_one.trans_le s.q1
theorem logW : log s.W = s.ℓ := rfl
theorem Wp : 0 < s.W := s.a.w_pos
theorem W1 : 1 ≤ s.W := by unfold W; linarith [s.a.w_ge]
theorem ℓp : 0 < s.ℓ := s.a.ell_pos
theorem q4 : s.q ^ 4 ≤ s.ℓ :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans s.slow)
theorem q_le : s.q ≤ s.ℓ :=
  (le_self_pow₀ s.q1 (by decide : 4 ≠ 0)).trans s.q4
theorem q2 : s.q ^ 2 ≤ s.ℓ :=
  (pow_le_pow_right₀ s.q1 (by decide : 2 ≤ 4)).trans s.q4
theorem ℓ1 : 1 ≤ s.ℓ := s.q1.trans s.q_le
theorem ℓ_le : s.ℓ ≤ s.W := by
  rw [← s.logW]
  linarith [log_le_sub_one_of_pos s.Wp]
theorem ℓpow {n : ℕ} (hn : n ≤ 1000) : s.ℓ ^ n ≤ s.W :=
  (pow_le_pow_right₀ s.ℓ1 hn).trans s.wide
theorem slow_log : s.q ^ 4 ≤ log s.ℓ := (le_log_iff_exp_le s.ℓp).mpr s.slow
theorem Pp : 0 < (s.P : ℝ) := rounded_pos _
theorem Rp : 0 < (s.R : ℝ) := rounded_pos _
theorem Up : 0 < (s.U : ℝ) := rounded_pos _
theorem Jlo : s.q ^ 2 * s.ℓ ≤ s.J := rounded_lo _
theorem J1 : 1 ≤ s.J :=
  (one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.q1) s.ℓ1).trans s.Jlo
theorem Jp : 0 < s.J := zero_lt_one.trans_le s.J1
theorem Jhi : s.J ≤ 2 * (s.q ^ 2 * s.ℓ) :=
  rounded_double (one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.q1) s.ℓ1)
theorem ℓ_le_J : s.ℓ ≤ s.J :=
  (le_mul_of_one_le_left s.ℓp.le (one_le_pow₀ s.q1)).trans s.Jlo
theorem Ulo : s.W * s.ℓ ≤ log s.U := rounded_lo _
theorem Uhi : log s.U ≤ 2 * (s.W * s.ℓ) :=
  rounded_double (one_le_mul_of_one_le_of_one_le s.W1 s.ℓ1)
theorem U1 : 1 ≤ (s.U : ℝ) :=
  ((log_nonneg_iff s.Up).mp ((mul_nonneg s.Wp.le s.ℓp.le).trans s.Ulo))
theorem Plo : s.q ^ 6 * s.W * s.ℓ ≤ log s.P := rounded_lo _
theorem Phi : log s.P ≤ 2 * (s.q ^ 6 * s.W * s.ℓ) :=
  rounded_double (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.q1) s.W1) s.ℓ1)
theorem mlo : s.ℓ * s.q ≤ s.m := Nat.le_ceil _
theorem mhi : (s.m : ℝ) ≤ 2 * (s.ℓ * s.q) := by
  have a := one_le_mul_of_one_le_of_one_le s.ℓ1 s.q1
  exact (Nat.ceil_lt_add_one (zero_le_one.trans a)).le.trans (by linarith)

theorem log_bStar : log s.bStar - log (log 2) = s.q * s.ℓ := by
  unfold bStar
  rw [log_mul (log_pos (by norm_num)).ne' (rpow_pos_of_pos s.Wp _).ne',log_rpow s.Wp,s.logW]
  ring

theorem large_diameter {c : ℝ} (hc : 0 ≤ c) (lim : 2 * c ≤ s.q ^ 4) :
    (s.P : ℝ) ^ c < s.a.d := by
  rw [← log_lt_log_iff (rpow_pos_of_pos s.Pp _) s.a.diameter_pos,log_rpow s.Pp]
  refine (mul_le_mul_of_nonneg_left s.Phi hc).trans_lt (lt_of_le_of_lt ?_ s.huge)
  change _ ≤ s.q ^ 10 * s.W * s.ℓ
  have := mul_le_mul_of_nonneg_right lim
    (mul_nonneg (mul_nonneg (pow_nonneg s.qp.le 6) s.Wp.le) s.ℓp.le)
  linarith only [this]

end Scales
end BabaiDiameter.LogLog
