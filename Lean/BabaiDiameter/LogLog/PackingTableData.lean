import BabaiDiameter.LogLog.PackingReduction

/-! Scales for the simultaneous record bounds on a soluble table. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Tables

abbrev depth (s : Scales) := ⌈10^60*s.ℓ⌉₊

structure Rates (s : Scales) where
  k : ℝ
  B : ℝ
  M : ℝ
  T : ℝ
  v : ℝ
  u : ℝ
  r : ℝ
  big : 10^30 ≤ k
  count : (s.count:ℝ)+1 ≤ k
  size : 10*s.W ≤ k^2/10
  gap : s.W^2 ≤ k^2
  kb : k^2 ≤ B
  dep : (2:ℝ)^(depth s) ≤ B
  huge : B^10000000 ≤ M
  room : M^100000000 ≤ T
  spectral : k^1000000 ≤ T
  high : T^100 ≤ (s.R:ℝ)^(0.009:ℝ)
  lo : 10 ≤ v
  ladder : ((depth s:ℝ)+1)*(s.count+1)*10000*v ≤ u
  len : (4:ℝ)^(depth s)*u ≤ r
  outer : M^5000000 ≤ v/2
  rp : 2 ≤ r
  fit : (4*r)^2 ≤ T
  fit' : 20*r ≤ T

variable {s : Scales} (b : Rates s)

theorem Rates.kp : 0 < b.k := by linarith only [b.big]

theorem Rates.top : 10^30 ≤ b.T := b.big.trans
  ((le_self_pow₀ (by linarith only [b.big] : 1 ≤ b.k) (by decide)).trans b.spectral)

theorem Rates.sub : b.k^2 ≤ b.T :=
  (pow_le_pow_right₀ (by linarith only [b.big] : 1 ≤ b.k) (by decide)).trans b.spectral

theorem Rates.small : 10*s.W ≤ b.T :=
  b.size.trans ((by linarith only [sq_nonneg b.k] : b.k^2/10 ≤ b.k^2).trans b.sub)

theorem Rates.cost : b.T^100 ≤ s.R :=
  b.high.trans ((Real.rpow_le_rpow_of_exponent_le s.R1
    (by norm_num : (0.009:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

theorem Rates.test : 10*b.r ≤ b.T^100 := by
  refine (show 10*b.r ≤ b.T by linarith only [b.rp,b.fit']).trans ?_
  exact le_self_pow₀ (by linarith only [b.top]) (by decide)

end Tables
end BabaiDiameter.LogLog.Packing
