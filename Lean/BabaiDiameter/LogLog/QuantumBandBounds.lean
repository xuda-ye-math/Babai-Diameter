import BabaiDiameter.LogLog.QuantumBandMatrix

/-! Choice of mesh and absorption of the logarithmic loss. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Band

variable {ι : Type} [Fintype ι] {d L K : ℝ}

theorem mesh (large : 10^20 ≤ K) :
    ∃ m : ℕ, 0 < m ∧ K^75 ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*K^75 := by
  have one : (1:ℝ) ≤ K := by linarith only [large]
  have p : 1 ≤ K^75 := one_le_pow₀ one
  have lo := Nat.le_ceil (K^75)
  refine ⟨⌈K^75⌉₊,Nat.cast_pos.mp (zero_lt_one.trans_le (p.trans lo)),lo,?_⟩
  apply (Nat.ceil_lt_add_one (zero_le_one.trans p)).le.trans
  linarith only [p]

theorem mesh_error {m : ℝ} (kp : 1 ≤ K) (lo : K^75 ≤ m) (hi : m ≤ 2*K^75) :
    2*(1/m) + 16*m^2*(1/K^240) ≤ 66/K^75 := by
  have p := zero_lt_one.trans_le kp
  have pm : 0 < m := lt_of_lt_of_le (by positivity) lo
  have first := one_div_le_one_div_of_le (by positivity) lo
  have other : 16*m^2*(1/K^240) ≤ 64/K^75 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pm.le hi 2)
      (by positivity : 0 ≤ K^75)
    have q : K^225 ≤ K^240 := pow_le_pow_right₀ kp (by decide)
    linarith only [t,q]
  apply (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 2)) other).trans_eq
  ring

theorem absorb {v r w m : ℝ} (vp : 0 < v) (rp : 0 ≤ r)
    (large : 10^20 ≤ K) (size : log L ≤ K^2)
    (mass : 1 ≤ 6*(1+log L)*v*r)
    (lo : K^75 ≤ m) (hi : m ≤ 2*K^75)
    (bound : v/4*w ≤ 2*(1/m) + 16*m^2*(1/K^240)) : w ≤ r/K^60 := by
  have kp : 1 ≤ K := by linarith only [large]
  have pk := zero_lt_one.trans_le kp
  have q := bound.trans (mesh_error kp lo hi)
  have t : 1 ≤ 12*K^2*v*r := by
    have h : 6*(1+log L) ≤ 12*K^2 := by linarith only [size,one_le_pow₀ (n:=2) kp]
    exact mass.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h vp.le) rp)
  have hk : 3168 ≤ K^13 := by
    have a : K^1 ≤ K^13 := pow_le_pow_right₀ kp (by decide)
    rw [pow_one] at a
    linarith only [large,a]
  have b : 264 ≤ v*r*K^15 := by
    linarith only [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ K^13),hk]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < v/4)
  apply q.trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ K^60)]

end Band
end BabaiDiameter.LogLog.Quantum
