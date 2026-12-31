import BabaiDiameter.LogLog.QuantumVectorsCompression

/-! Entropy errors only see the logarithm of the support size. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace PhaseVectors

variable {G I : Type} {d m : ℝ} {j J : ℕ}

def room (d : ℝ) (J : ℕ) : ℝ := (2*d)^2*2^J

theorem room_bounds (dp : 1 ≤ 2*d) (J : ℕ) :
    1 ≤ room d J ∧ (2*d)^2 ≤ room d J ∧ (2:ℝ)^J ≤ room d J := by
  have h : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  have t : 1 ≤ (2*d)^2 := one_le_pow₀ dp
  exact ⟨one_le_mul_of_one_le_of_one_le t h,le_mul_of_one_le_right (sq_nonneg _) h,
    le_mul_of_one_le_left (by positivity) t⟩

theorem log_rank (dp : 1 ≤ 2*d) (size : log (4*d) ≤ m) :
    log ((2*d)^2) ≤ 2*m := by
  rw [log_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    ((log_le_log (zero_lt_one.trans_le dp) (by linarith only [dp] : 2*d ≤ 4*d)).trans size)
    (by norm_num)

theorem log_error (dp : 1 ≤ 2*d) (size : log (4*d) ≤ m)
    (big : 10^10 ≤ m) (ju : (J:ℝ) ≤ m^110) :
    log (2*room d J/(1/m^400)) ≤ 404*m^110 := by
  have p := zero_lt_one.trans_le dp
  have k : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le k
  have q : m^1 ≤ m^110 := pow_le_pow_right₀ k (by decide)
  rw [pow_one] at q
  have h : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [room,one_div,div_inv_eq_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow 2,log_pow m]
  norm_num
  have high := log_rank dp size
  rw [log_pow,Nat.cast_ofNat] at high
  linarith only [high,log_le_self mp.le,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg J),h,ju,q,k]

theorem continuity_cost (dp : 1 ≤ 2*d) (size : log (4*d) ≤ m)
    (big : 10^10 ≤ m) (ju : (J:ℝ) ≤ m^110) :
    8*(1/m^400)*log (2*room d J/(1/m^400)) ≤ 1/m^50 := by
  have k : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le k
  apply (mul_le_mul_of_nonneg_left (log_error dp size big ju) (by positivity)).trans
  field_simp
  have h : m^1 ≤ m^240 := pow_le_pow_right₀ k (by decide)
  rw [pow_one] at h
  linarith only [big,h]

theorem leakage_size (big : 10^10 ≤ m) : 1/m^400 ≤ 1/32 := by
  have k : 1 ≤ m := by linarith only [big]
  have h : m^1 ≤ m^400 := pow_le_pow_right₀ k (by decide)
  rw [pow_one] at h
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h,big])

theorem gap (big : 10^10 ≤ m) : 4*(1/m^40)+2*(1/m^50) ≤ 1/m^35 := by
  have k : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le k
  have e : 1/m^50 ≤ 1/m^40 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ k (by decide))
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))).trans
  field_simp
  have h : m^1 ≤ m^5 := pow_le_pow_right₀ k (by decide)
  rw [pow_one] at h
  linarith only [big,h]

theorem exceeds (big : 10^10 ≤ m) (jl : m^100 ≤ (J:ℝ)) : 3*m < J*(1/m^40) := by
  have k : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le k
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right jl (by positivity))
  field_simp
  have h : m^1 ≤ m^59 := pow_le_pow_right₀ k (by decide)
  rw [pow_one] at h
  linarith only [big,h]

end PhaseVectors
end BabaiDiameter.LogLog.Quantum
