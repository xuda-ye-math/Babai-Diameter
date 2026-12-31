import BabaiDiameter.LogLog.BridgeLikelihood

/-! Explicit scales for the local projection construction. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

structure Scale where
  J : ℝ
  R : ℝ
  m : ℕ
  entropy : log 2 ≤ J
  large : exp (10^6) ≤ R
  positive : 1 ≤ m
  short : (m:ℝ)^1000 ≤ R

namespace Scale
variable (s : Scale)

-- Keep large natural powers folded during elaboration.
@[irreducible] def power (n : ℕ) := s.R^n
def ρ := s.power 1135
def T := s.power 1153
def L := s.T * √s.R
def Λ := s.power 2289
def ξ := 1 / (100000*(s.m:ℝ))
def c := 1+s.ξ
def a := s.ξ * √s.J / (4*s.c*s.power 1151)
def A := exp (log s.R/20)

theorem Rp : 0 < s.R := (exp_pos _).trans_le s.large
theorem Jp : 0 < s.J := (log_pos (by norm_num : (1:ℝ) < 2)).trans_le s.entropy
theorem mp : (1:ℝ) ≤ s.m := by exact_mod_cast s.positive

theorem J_half : 1/2 ≤ s.J := by
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at b
  linarith only [b,s.entropy]

theorem log_large : 10^6 ≤ log s.R := by
  rw [← exp_le_exp,exp_log s.Rp]
  exact s.large

theorem log_pos : 0 < log s.R := by linarith only [s.log_large]

private theorem exp_square (x : ℝ) (h : 0 ≤ x) : (1+x/2)^2 ≤ exp x := by
  have a := pow_le_pow_left₀ (by positivity) (add_one_le_exp (x/2)) 2
  rw [sq (exp _),← exp_add,add_halves] at a
  rwa [add_comm (x/2)] at a

theorem log_scale : 250000 * log s.R ≤ s.R := by
  have h := exp_square _ s.log_pos.le
  rw [exp_log s.Rp] at h
  linarith only [h,mul_le_mul_of_nonneg_right s.log_large s.log_pos.le,s.log_pos]

theorem R_large : 1000000 ≤ s.R := by linarith only [s.log_scale,s.log_large]

theorem R1 : 1 ≤ s.R := by linarith only [s.R_large]

theorem pow_mono {i j : ℕ} (h : i ≤ j) : s.R^i ≤ s.R^j := pow_le_pow_right₀ s.R1 h

theorem power_eq (n : ℕ) : s.power n = s.R^n := by unfold power; rfl

theorem power_pos (n : ℕ) : 0 < s.power n := by rw [s.power_eq]; exact pow_pos s.Rp _

theorem power_one : s.power 1 = s.R := by rw [s.power_eq,pow_one]

theorem power_mono {i j : ℕ} (h : i ≤ j) : s.power i ≤ s.power j := by
  rw [s.power_eq,s.power_eq]
  exact s.pow_mono h

theorem power_mul (i j : ℕ) : s.power i * s.power j = s.power (i+j) := by
  rw [s.power_eq,s.power_eq,s.power_eq,pow_add]

theorem power_sq (i : ℕ) : s.power i ^ 2 = s.power (i+i) := by rw [sq,s.power_mul]

theorem power_R (i : ℕ) : s.power i * s.R = s.power (i+1) := by
  rw [s.power_eq,s.power_eq,pow_succ]

theorem sqrt_large : 1000 ≤ √s.R := by
  exact le_sqrt_of_sq_le (by linarith only [s.R_large])

theorem ρp : 0 < s.ρ := s.power_pos _
theorem Tp : 0 < s.T := s.power_pos _
theorem Lp : 0 < s.L := mul_pos s.Tp (sqrt_pos.mpr s.Rp)
theorem Λp : 0 < s.Λ := s.power_pos _

theorem ξp : 0 < s.ξ := by
  have p := lt_of_lt_of_le zero_lt_one s.mp
  unfold ξ
  positivity

theorem ξ1 : s.ξ ≤ 1 := by
  unfold ξ
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show 1 ≤ 100000*(s.m:ℝ) by linarith only [s.mp]) |>.trans_eq (by norm_num)

theorem c1 : 1 ≤ s.c := le_add_of_nonneg_right s.ξp.le
theorem c2 : s.c ≤ 2 := by unfold c; linarith only [s.ξ1]
theorem cp : 0 < s.c := zero_lt_one.trans_le s.c1

theorem ap : 0 < s.a := by
  unfold a
  have j := s.Jp
  have r := s.power_pos 1151
  have x := s.ξp
  have c := s.cp
  positivity

end Scale

end BabaiDiameter.LogLog.Bridge
