import BabaiDiameter.LogLog.Mother
import BabaiDiameter.LogLog.WordSelection

/-! The test register and the dimension both fit in the model scale.
The total continuity error over all positions is at most one. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

namespace Count

variable {s : Scales}

theorem tests (large : 10^600 ≤ s.q) : (testCount s:ℝ) ≤ s.P := by
  obtain ⟨lo,hi,_,_⟩ := count_specs large
  have l : 1 ≤ (testCount s:ℝ) := Nat.one_le_cast.mpr (le_trans (by decide) lo)
  exact (le_self_pow₀ l (by decide : 20 ≠ 0)).trans (hi.trans s.W_le_P)

theorem price (large : 10^600 ≤ s.q) :
    (testCount s:ℝ) * 10^243 * (2*(1/(s.P:ℝ)^10) + 2*(1/(s.P:ℝ)^7)) ≤ 1/100 := by
  have big : (10:ℝ)^243 ≤ s.P :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 243 ≤ 600)).trans
      (large.trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P)))
  have h : 1/(s.P:ℝ)^10 ≤ 1/(s.P:ℝ)^7 :=
    one_div_le_one_div_of_le (pow_pos s.Pp _) (pow_le_pow_right₀ s.P1 (by decide))
  have b : 2*(1/(s.P:ℝ)^10) + 2*(1/(s.P:ℝ)^7) ≤ 4*(1/(s.P:ℝ)^7) := by
    linarith only [h]
  have p := s.Pp
  apply (mul_le_mul (mul_le_mul (tests large) big (by positivity) p.le) b
    (by positivity) (by positivity)).trans
  field_simp
  linarith only [s.P_large,le_self_pow₀ s.P1 (by decide : 5 ≠ 0)]

theorem room {n : ℕ} (nl : (n:ℝ) ≤ s.P) :
    2*(n:ℝ)*(2/(s.P:ℝ)^10) ≤ 1/(s.P:ℝ)^6 := by
  have p := s.Pp
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nl (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ 2/(s.P:ℝ)^10)).trans
  field_simp
  linarith only [s.P_large,le_self_pow₀ s.P1 (by decide : 3 ≠ 0)]

theorem error (large : 10^600 ≤ s.q) (d : Mother s) {n : ℕ} (nl : (n:ℝ) ≤ s.P) :
    (n:ℝ)*(2*(testCount s:ℝ)*Fintype.card d.I*(1/(s.P:ℝ)^6)*
      log (exp 1 / (1/(s.P:ℝ)^6))) ≤ 1 := by
  have p := s.Pp
  have dim : (Fintype.card d.I:ℝ) ≤ s.P :=
    d.hi.trans (s.Y_power (by norm_num; linarith only [s.ℓ_large]))
  have logb : log (exp 1 / (1/(s.P:ℝ)^6)) ≤ 7*(s.P:ℝ) := by
    rw [log_div (by positivity) (by positivity),log_exp,one_div,log_inv,log_pow,Nat.cast_ofNat]
    linarith only [s.P1,log_le_sub_one_of_pos p]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logb
    (by positivity : 0 ≤ 2*(testCount s:ℝ)*Fintype.card d.I*(1/(s.P:ℝ)^6)))
    (Nat.cast_nonneg n)).trans
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (tests large) (by norm_num : (0:ℝ) ≤ 2))
    dim (Nat.cast_nonneg _) (by positivity)
  apply (mul_le_mul nl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(s.P:ℝ)^6))
    (by positivity : 0 ≤ 7*(s.P:ℝ))) (by positivity) p.le).trans
  field_simp
  linarith only [s.P_large,le_self_pow₀ s.P1 (by decide : 2 ≠ 0)]

theorem finish (large : 10^600 ≤ s.q) (d : Mother s) {n : ℕ} (nl : (n:ℝ) ≤ s.P)
    (gain : (n:ℝ)*(1/(10*10^243)*log (testCount s)) ≤
      2*log (Fintype.card d.I) + n*(2*(testCount s:ℝ)*Fintype.card d.I*(1/(s.P:ℝ)^6)*
        log (exp 1 / (1/(s.P:ℝ)^6)))) :
    (n:ℝ)*s.ℓ ≤ 10^250*s.W := by
  have bound : log (Fintype.card d.I) ≤ 2*s.W := by
    have h := log_le_log (by positivity) d.hi
    rw [log_pow,s.logY,Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])) (by norm_num))
  have lower := mul_le_mul_of_nonneg_left (count_specs large).2.2.1 (Nat.cast_nonneg n)
  linarith only [lower,gain,error large d nl,bound,s.W1]

end Count
end BabaiDiameter.LogLog.Quantum
