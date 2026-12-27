import BabaiDiameter.Posterior.Diffuse

/-! Finite parameters for restricted coefficient tests and posterior moments. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real

/-- The moment order is 4n. All logarithmic losses are recorded explicitly. -/
structure Scale where
  h : ℝ
  W : ℝ
  ζ : ℝ
  ε : ℝ
  n : ℕ
  wp : 100 ≤ W
  zp : 0 < ζ
  zs : ζ ≤ 1/100
  np : 0 < n
  lower : 2000*W*n ≤ h
  loss : 1000*W ≤ ζ*n
  rare : exp (-W) ≤ ζ
  en : 0 ≤ ε
  es : ε ≤ ζ/10000*exp (-(3*W))

namespace Scale
variable (s : Scale)
noncomputable def τ := exp (s.ζ*s.n/100)
noncomputable def size := exp (s.h+s.h/1000)
noncomputable def diagonal := exp (s.h/1000)
noncomputable def atom := exp (-(9*s.h/10))
noncomputable def small := exp (-(3*s.h/4))

theorem wpos : 0 < s.W := lt_of_lt_of_le (by norm_num) s.wp
theorem npos : 0 < (s.n:ℝ) := Nat.cast_pos.mpr s.np
theorem nlarge : 1 ≤ (s.n:ℝ) := by exact_mod_cast s.np
theorem wn : s.W ≤ s.W*s.n := le_mul_of_one_le_right s.wpos.le s.nlarge
theorem hn : 200000*s.n ≤ s.h := by
  linarith only [s.lower,mul_le_mul_of_nonneg_right s.wp s.npos.le]
theorem hw : 2000*s.W ≤ s.h := by linarith only [s.wn,s.lower]
theorem huge : 200000 ≤ s.h := by linarith only [s.wp,s.hw]
theorem hpos : 0 < s.h := lt_of_lt_of_le (by norm_num) s.huge
theorem slack : 100000 ≤ s.ζ*s.n := by linarith only [s.loss,s.wp]
theorem small_loss : s.ζ*s.n ≤ s.h/1000 := by
  linarith only [mul_le_mul_of_nonneg_right s.zs s.npos.le,s.hn,s.npos]
theorem τ_one : 1 ≤ s.τ := one_le_exp (by linarith only [s.slack])
theorem τ_pos : 0 < s.τ := exp_pos _
theorem diag_pos : 0 < s.diagonal := exp_pos _
theorem size_pos : 0 < s.size := exp_pos _
theorem atom_pos : 0 < s.atom := exp_pos _
theorem small_pos : 0 < s.small := exp_pos _
theorem diffuse : s.atom ≤ s.small := exp_le_exp.mpr (by linarith only [s.hpos])
theorem full : exp (-s.h) ≤ s.atom := exp_le_exp.mpr (by linarith only [s.hpos])
theorem single : s.size*(exp (-s.h)*s.small) ≤ exp (-(s.h/2)) := by
  rw [size,small,← exp_add,← exp_add,exp_le_exp]
  linarith only [s.hpos]
theorem double : s.size^2*(exp (-s.h)*(s.atom*s.atom)) ≤ exp (-(s.h/2)) := by
  rw [size,atom,sq,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [s.hpos]
theorem commutator : s.atom+s.τ*s.atom ≤ s.small := by
  have e : 2 ≤ exp (s.h/100) := by
    linarith only [add_one_le_exp (s.h/100),s.huge]
  apply le_trans (b := 2*s.τ*s.atom)
  · linarith only [le_mul_of_one_le_left s.atom_pos.le s.τ_one]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e s.τ_pos.le)
    s.atom_pos.le)
  rw [τ,atom,small,← exp_add,← exp_add,exp_le_exp]
  linarith only [s.small_loss,s.hpos]

end Scale
end BabaiDiameter.Testing
