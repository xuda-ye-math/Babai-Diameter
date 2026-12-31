import BabaiDiameter.LogLog.QuantumEnsemble

/-! Error and dimension budgets for rounding the conjugation action. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace QuotientBounds

variable {d j : ℕ} {P : ℝ}

private theorem exp_le (large : 10^400 ≤ P) :
    10^244 ≤ P :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (244:ℕ) ≤ 400)).trans large

private theorem dimension (lo : 10^400 ≤ (d:ℝ)) :
    (10:ℝ)^244 * (d:ℝ)^2 ≤ (d:ℝ)^6 := by
  have h : 1 ≤ (d:ℝ) := by linarith only [hundred_le lo]
  have le := (exp_le lo).trans (le_self_pow₀ h (by decide : (4:ℕ) ≠ 0))
  exact (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (d:ℝ)^2)).trans_eq
    (pow_add (d:ℝ) 4 2).symm

theorem rank (lo : 10^400 ≤ (d:ℝ)) (bound : d^6 ≤ j + 2*(d*d)) :
    d^6 ≤ 2*j := by
  have four : (4:ℝ) ≤ 10^244 :=
    (by norm_num : (4:ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by decide))
  have a := (mul_le_mul_of_nonneg_right four (by positivity : 0 ≤ (d:ℝ)^2)).trans
    (dimension lo)
  rw [sq] at a
  have b : 4*(d*d) ≤ d^6 := by exact_mod_cast a
  omega

private theorem deficit {b m n γ e : ℝ} (hg : 0 ≤ γ)
    (small : m ≤ γ*b) (lo : b ≤ n + 2*m) (hi : n ≤ b)
    (err : e ≤ γ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    b * (1 - 10*γ) + 2*m + e*n ≤ (1-γ)*n := by
  linarith only [small,lo,mul_le_mul_of_nonneg_left hi hg,mul_le_mul_of_nonneg_right err hn,hm]

theorem trace (large : 10^400 ≤ P) (lo : 10^400 ≤ (d:ℝ))
    (lower : d^6 ≤ j + 2*(d*d)) (upper : j ≤ d^6) :
    (d:ℝ)^6 * (1-1/10^243) + 2*((d:ℝ)*(d:ℝ)) + 13*(1/P^40000)*(j:ℝ) ≤
      (1-1/10^244)*(j:ℝ) := by
  have hp : (1:ℝ) ≤ P := by linarith only [hundred_le large]
  have p : 0 < P := zero_lt_one.trans_le hp
  have eq : (1:ℝ)/10^243 = 10*(1/10^244) := by
    rw [show (244:ℕ) = 243 + 1 by decide,pow_succ,mul_one_div,div_mul_eq_div_div]
    field_simp
  rw [eq]
  apply deficit (by positivity) _ _ _ _ (Nat.cast_nonneg _) (by positivity)
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm,← sq]
    exact dimension lo
  · exact_mod_cast lower
  · exact_mod_cast upper
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul (by linarith only [hundred_le large] : 13 ≤ P) (exp_le large)
      (by positivity) p.le).trans
    rw [← sq]
    exact pow_le_pow_right₀ hp (by decide)

theorem commutator (large : 10^400 ≤ P) (dim : (d:ℝ)^10 ≤ P) (hd : 1 ≤ (d:ℝ)) :
    20 * (d:ℝ)^6 * ((d:ℝ)*(d:ℝ)) * (1/P^300000) ≤ 1/P^40000 := by
  have hp : 1 ≤ P := by linarith only [hundred_le large]
  have p : 0 < P := zero_lt_one.trans_le hp
  have h := (pow_le_pow_right₀ hd (by decide : (6+2:ℕ) ≤ 10)).trans dim
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_assoc (20:ℝ),← sq,← pow_add]
  have h' := mul_le_mul (by linarith only [hundred_le large] : 20 ≤ P) h (by positivity) p.le
  apply (mul_le_mul_of_nonneg_right h' (pow_nonneg p.le _)).trans
  rw [← sq,← pow_add]
  exact pow_le_pow_right₀ hp (by decide)

theorem kernel (large : 10^400 ≤ P) (dim : (d:ℝ)^10 ≤ P) (hd : 1 ≤ (d:ℝ)) :
    (d:ℝ)^6 * (1/P^1000000) ≤ (1/P^40000)^2 := by
  have hp : 1 ≤ P := by linarith only [hundred_le large]
  have p : 0 < P := zero_lt_one.trans_le hp
  rw [← mul_div_assoc,mul_one,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_mul]
  apply (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hd (by decide : (6:ℕ) ≤ 10)).trans dim)
    (pow_nonneg p.le _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hp (by decide)

theorem errors (large : 10^400 ≤ P) :
    10*(1/P^40000) < 1 ∧ 4*(10*(1/P^40000)) ≤ 1/P^20000 ∧
    13*(1/P^40000) ≤ 1/P^30000 := by
  have hp : 1 ≤ P := by linarith only [hundred_le large]
  have p : 0 < P := zero_lt_one.trans_le hp
  have a : 40*(1/P^40000) ≤ 1/P^30000 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right
      (by linarith only [hundred_le large] : 40 ≤ P) (pow_nonneg p.le _)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  have b : 1/P^30000 ≤ 1/P^20000 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp (by decide))
  have c : 1/P^20000 ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ hp) |>.trans_eq one_div_one
  have scalar {x y z : ℝ} (h : 40*x ≤ y) (i : y ≤ z) (j : z ≤ 1) (u : 0 ≤ x) :
      10*x < 1 ∧ 4*(10*x) ≤ z ∧ 13*x ≤ y := by
    constructor
    · linarith only [h,i,j]
    · exact ⟨by linarith only [h,i], by linarith only [h,u]⟩
  exact scalar a b c (by positivity)

theorem sharp (large : 10^400 ≤ P) :
    2 * (1/P^(10^7:ℕ)) ≤ 1/P^40000 := by
  have hp : 1 ≤ P := by linarith only [hundred_le large]
  have p : 0 < P := zero_lt_one.trans_le hp
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right
    (by linarith only [hundred_le large] : 2 ≤ P) (pow_nonneg p.le _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hp (by decide)

end QuotientBounds
end BabaiDiameter.LogLog.Quantum
