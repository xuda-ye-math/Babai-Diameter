import BabaiDiameter.LogLog.BridgeActiveScales

/-! Room for tests, words, and the terminal family of records. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN Matrix
open scoped Classical

namespace Bridge.Active

theorem room {s : Scales} {x : Stage s} (a : Active x) (large : 10^600 ≤ s.q) :
    (10:ℝ)^a.N.m ≤ a.N.R ∧
    (2:ℝ)^(a.N.m+1)*s.W^13 ≤ a.N.R^(0.002:ℝ) ∧
    s.W^5 ≤ a.N.R^(0.001:ℝ) ∧
    (a.N.m:ℝ)+1 ≤ a.N.R^(0.001:ℝ) ∧
    8*s.W^5 ≤ a.N.R^31 ∧
    4*(s.count:ℝ)^2 ≤ a.N.R^2 := by
  rw [a.m,a.R]
  have word := word_room s
  have mid : s.W^3 ≤ s.W^5 := pow_le_pow_right₀ s.W1 (by decide)
  have top : s.W^5 ≤ (s.R:ℝ) := word.trans (rpow_le_self_of_one_le s.R1 (by norm_num))
  refine ⟨ten_m s,list_room s,word,(m_room s).trans (mid.trans word),?_,?_⟩
  · have high : 8 ≤ (s.R:ℝ) :=
      (show (8:ℝ) ≤ exp (10^6) by linarith only [add_one_le_exp ((10:ℝ)^6)]).trans (rad_large s)
    apply (mul_le_mul high top (pow_nonneg s.Wp.le _) s.Rp.le).trans
    rw [←sq]
    exact pow_le_pow_right₀ s.R1 (by decide)
  · have high : (10:ℝ)^501 ≤ s.W :=
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (10:ℝ)) (by decide : 501 ≤ 600)).trans
        (large.trans (s.q_le.trans s.ℓ_le))
    have b : (s.count:ℝ) ≤ s.W^2 := by
      rw [sq]
      exact s.count_le.trans (mul_le_mul_of_nonneg_right high s.Wp.le)
    have j : 2*(s.count:ℝ) ≤ s.W^3 := by
      rw [pow_succ']
      exact mul_le_mul (by linarith only [s.W_large]) b (Nat.cast_nonneg _) s.Wp.le
    rw [show 4*(s.count:ℝ)^2 = (2*(s.count:ℝ))^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (j.trans (mid.trans top)) _

end Bridge.Active

end BabaiDiameter.LogLog
