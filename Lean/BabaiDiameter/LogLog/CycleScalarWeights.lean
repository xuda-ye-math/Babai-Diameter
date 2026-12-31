import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Poisson weights on a cycle and the edge gap. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.CycleScalar
open Real Finset

def weight (m : ℕ) (u : ℝ) (i : ℕ) := (u^i + u^(m-i))/(1+u^m)

def numerator (m : ℕ) (u : ℝ) := (1-u^m)*(1-u^2)/(1+u^m)

variable {m : ℕ} {u : ℝ}

theorem first (up : 0 ≤ u) (m : ℕ) : weight m u 0 = 1 := by
  simp only [weight,pow_zero,tsub_zero]
  exact div_self (by positivity)

theorem symmetric (hm : 4 ≤ m) (u : ℝ) : weight m u (m-1) = weight m u 1 := by
  unfold weight
  rw [show m-(m-1) = 1 by omega,add_comm]

theorem bound (up : 0 ≤ u) (us : u ≤ 1) {i : ℕ} (hi : i < m) :
    0 ≤ weight m u i ∧ weight m u i ≤ 1 := by
  unfold weight
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have a := sub_nonneg.mpr (pow_le_one₀ (n := i) up us)
  have b := sub_nonneg.mpr (pow_le_one₀ (n := m-i) up us)
  have c : u^i * u^(m-i) = u^m := by rw [← pow_add,Nat.add_sub_of_le hi.le]
  linarith only [mul_nonneg a b,c]

theorem choice (hm : 4 ≤ m) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ 1-u^m ≤ 1/m ∧
      1/(8*(m:ℝ)^3) ≤ 1 - weight m u 1 := by
  have m4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have p : 0 < 1/(m:ℝ)^2 := by positivity
  have s : 1/(m:ℝ)^2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  let u := 1 - 1/(m:ℝ)^2
  have up : 0 < u := sub_pos.mpr s
  have us : u < 1 := sub_lt_self _ p
  have tail : 1-u^m ≤ 1/m := by
    have h := one_add_mul_le_pow (show -2 ≤ -(1/(m:ℝ)^2) by linarith) m
    rw [← sub_eq_add_neg,mul_neg,show (m:ℝ)*(1/(m:ℝ)^2) = 1/m by field_simp] at h
    unfold u
    linarith only [h]
  refine ⟨u,up,us,tail,?_⟩
  have lower : (1:ℝ)/2 ≤ u^m := by
    have a : (1:ℝ)/m ≤ 1/2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith only [tail,a]
  have sum : (m:ℝ)/4 ≤ ∑ j ∈ range (m-1), u^j := by
    calc
      _ ≤ ∑ _j ∈ range (m-1), (1:ℝ)/2 := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
        linarith
      _ ≤ _ := sum_le_sum fun _ hj => lower.trans (pow_le_pow_of_le_one up.le us.le
        (le_trans (mem_range.mp hj).le (Nat.sub_le _ _)))
  have e : u*u^(m-1) = u^m := by rw [← pow_succ',show m-1+1=m by omega]
  have gap : 1 - weight m u 1 =
      ((∑ j ∈ range (m-1), u^j)*(1-u)*(1-u))/(1+u^m) := by
    rw [weight,pow_one,geom_sum_mul_neg]
    have n : 1 + u^m ≠ 0 := by positivity
    field_simp
    linarith only [e]
  rw [gap,show 1-u=1/(m:ℝ)^2 by unfold u; ring]
  have upper : 1+u^m ≤ 2 := by linarith only [pow_le_one₀ (n := m) up.le us.le]
  have neat : 1/(8*(m:ℝ)^3) = ((m:ℝ)/4*(1/(m:ℝ)^2)*(1/(m:ℝ)^2))/2 := by
    field_simp
    ring
  rw [neat]
  exact div_le_div₀ (mul_nonneg (mul_nonneg ((by positivity : 0 ≤ (m:ℝ)/4).trans sum)
    p.le) p.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sum p.le) p.le)
    (by positivity) upper

end BabaiDiameter.LogLog.Quantum.CycleScalar
