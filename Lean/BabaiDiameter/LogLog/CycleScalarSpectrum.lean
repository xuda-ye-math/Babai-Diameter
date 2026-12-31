import BabaiDiameter.LogLog.CycleScalarWeights

/-! Summing the forward and reverse geometric progressions on a root of unity. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.CycleScalar
open Real Finset

open scoped ComplexConjugate
variable {m : ℕ} {u : ℝ} {z : ℂ}

theorem compare (hm : 4 ≤ m) (up : 0 ≤ u) :
    1 - (weight m u 1)^2 ≤ numerator m u := by
  have e : u^m = u*u^(m-1) := by rw [← pow_succ',show m-1+1=m by omega]
  let v := u^(m-1)
  have le : (1+u*v)^2 - (u+v)^2 ≤ (1-u*v)*(1-u^2)*(1+u*v) := by
    linarith only [sq_nonneg ((1-u^2)*v)]
  rw [weight,pow_one,numerator,e]
  change 1-((u+v)/(1+u*v))^2 ≤ _
  have vp : 0 ≤ v := pow_nonneg up _
  change _ ≤ (1-u*v)*(1-u^2)/(1+u*v)
  have pos : 0 < 1+u*v := by positivity
  field_simp
  linarith only [le]

theorem star_mul (hm : 0 < m) (hz : z^m = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one hz hm.ne']
  simp

private theorem backwards (u : ℂ) (hm : 0 < m) (hz : z^m = 1) :
    ∑ i ∈ range m, u^(m-i)*z^i = (conj z * u) * ∑ i ∈ range m, (conj z * u)^i := by
  rw [← sum_range_reflect (fun j => (conj z * u)^j),mul_sum]
  apply sum_congr rfl
  intro i hi
  have im := mem_range.mp hi
  have e : (conj z)^(m-i) = z^i := by
    calc
      _ = z^m * (conj z)^(m-i) := by rw [hz,one_mul]
      _ = z^i := by
        rw [show z^m = z^i*z^(m-i) by rw [← pow_add,Nat.add_sub_of_le im.le],
          mul_assoc,← mul_pow,star_mul hm hz,one_pow,mul_one]
  rw [← pow_succ',show m-1-i+1 = m-i by omega,mul_pow,e,mul_comm]

private theorem progressions (u : ℂ) (hm : 0 < m) (hz : z^m = 1) :
    (∑ i ∈ range m, (u^i+u^(m-i))*z^i) *
      ((1-z*u)*(1-conj z*u)) = (1-u^m)*(1-u^2) := by
  have a := geom_sum_mul_neg (z*u) m
  have b := geom_sum_mul_neg (conj z*u) m
  rw [mul_pow,hz,one_mul] at a
  rw [mul_pow,← map_pow,hz,map_one,one_mul] at b
  have forward : (∑ i ∈ range m, u^i*z^i) = ∑ i ∈ range m, (z*u)^i := by
    simp only [mul_pow,mul_comm (u^_)]
  simp only [add_mul,sum_add_distrib]
  rw [forward,backwards u hm hz,← mul_assoc,a,mul_comm (1-z*u),
    ← mul_assoc,mul_assoc (conj z*u),b]
  have c : (conj z*u)*(z*u) = u^2 := by
    rw [show (conj z*u)*(z*u) = (z*conj z)*u^2 by ring,star_mul hm hz,one_mul]
  linear_combination (u^m-1)*c

def value (m : ℕ) (u : ℝ) (z : ℂ) := numerator m u / ‖1-z*u‖^2

theorem spectrum (up : 0 < u) (us : u < 1) (hm : 0 < m) (hz : z^m = 1) :
    ∑ i ∈ range m, (weight m u i : ℂ)*z^i = (value m u z : ℂ) := by
  have nz : 1-z*(u:ℂ) ≠ 0 := by
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,Complex.norm_eq_one_of_pow_eq_one hz hm.ne',
      Complex.norm_of_nonneg up.le,one_mul] at e
    exact us.ne e.symm
  have e : ((‖1-z*(u:ℂ)‖^2 : ℝ) : ℂ) = (1-z*u)*(1-conj z*u) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [map_sub,map_one,map_mul,Complex.conj_ofReal]
  rw [value,Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))),e]
  simp only [weight,numerator,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
  simp only [div_eq_mul_inv]
  have a := progressions (u:ℂ) hm hz
  simp only [mul_right_comm _ (1+(u:ℂ)^m)⁻¹,← sum_mul]
  rw [a]

end BabaiDiameter.LogLog.Quantum.CycleScalar
