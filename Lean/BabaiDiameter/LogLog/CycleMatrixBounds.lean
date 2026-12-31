import BabaiDiameter.LogLog.CycleMatrixShifts

/-! Uniform numerical bounds for the cost comparison. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {m K n α : ℝ}

theorem log_floor (ml : 4 ≤ m) : 1 ≤ log m := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  have t := log_le_log (by norm_num : (0:ℝ) < 2^2)
    (by linarith only [ml] : 2^2 ≤ m)
  rw [log_pow,Nat.cast_ofNat] at t
  linarith only [h,t]

theorem spectral_floor (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K) :
    1/K^4 ≤ 1/(100*m^3) := by
  have k : 0 < K := by linarith only [big]
  have p : 0 < m := by linarith only [ml]
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [pow_le_pow_left₀ p.le mu 3,
    mul_le_mul_of_nonneg_right (show 800 ≤ K by linarith only [big])
      (by positivity : 0 ≤ K^3)]

theorem boundary (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K)
    (ap : 0 ≤ α) (sa : 1/(100*m^3) ≤ 1-α) (s : α < 1) :
    0 < 1-α^2 ∧ 1/(1-α^2) ≤ K^4 := by
  have k : 0 < K := by linarith only [big]
  have h : 1/K^4 ≤ 1-α^2 :=
    ((spectral_floor big ml mu).trans sa).trans (by nlinarith only [ap,s])
  have p : 0 < 1-α^2 := lt_of_lt_of_le (by positivity) h
  refine ⟨p,?_⟩
  rwa [div_le_iff₀ p,mul_comm,← div_le_iff₀ (by positivity : 0 < K^4)]

theorem tolerances (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K) (nn : 0 ≤ n) :
    m*(n/K^12) ≤ n/K^10 ∧ m*(2*n/K^20) ≤ 2*(n/K^10) ∧
      m*(20*log m)*(n/K^12) ≤ n/K^8 := by
  have k : 1 ≤ K := by linarith only [big]
  have kp := zero_lt_one.trans_le k
  have p : 0 < m := by linarith only [ml]
  have m2 : m ≤ K^2 := by nlinarith only [big,mu]
  have f : m*(n/K^12) ≤ n/K^10 := by
    apply (mul_le_mul_of_nonneg_right m2 (by positivity : 0 ≤ n/K^12)).trans_eq
    field_simp
  refine ⟨f,?_,?_⟩
  · have h : n/K^20 ≤ n/K^12 :=
      div_le_div_of_nonneg_left nn (by positivity) (pow_le_pow_right₀ k (by decide))
    rw [mul_div_assoc 2]
    linarith only [f,mul_le_mul_of_nonneg_left h p.le]
  have g : 20*log m ≤ K^2 := by
    nlinarith only [log_le_self p.le,mu,big]
  rw [mul_right_comm m]
  apply (mul_le_mul f g (by linarith only [log_floor ml]) (by positivity)).trans_eq
  field_simp

theorem absorb (big : 10^20 ≤ K) (ml : 4 ≤ m) (mu : m ≤ 2*K) (nn : 0 ≤ n) :
    n/K^10 + n/K^8 + 8*(n/K^6) ≤ n*log m/m := by
  have k : 1 ≤ K := by linarith only [big]
  have kp := zero_lt_one.trans_le k
  have mp : 0 < m := by linarith only [ml]
  have h {a : ℕ} (e : 6 ≤ a) : n/K^a ≤ n/K^6 :=
    div_le_div_of_nonneg_left nn (by positivity) (pow_le_pow_right₀ k e)
  calc
    _ ≤ 10*(n/K^6) := by linarith only [h (a:=10) (by decide),h (a:=8) (by decide)]
    _ ≤ n/m := by
      have t : 10*m ≤ K^6 := by
        have q := pow_le_pow_right₀ k (show 2 ≤ 6 by decide)
        nlinarith only [q,big,mu]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right t nn]
    _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right nn (log_floor ml)) mp.le

end Cycle
end BabaiDiameter.LogLog.Quantum
