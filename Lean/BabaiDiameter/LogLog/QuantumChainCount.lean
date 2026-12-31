import BabaiDiameter.LogLog.QuantumChainShort

/-! A single threshold excludes chains in the original ball and in
all quotient balls of the indicated model dimension. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Chain

variable {P W m : ℝ}

set_option maxRecDepth 4096 in
theorem room (large : 10^400 ≤ P) (small : W ≤ P) (upper : m ≤ 10^500*W+1) :
    (2+4*m)*P^100 ≤ P^100000 := by
  have h := hundred_le large
  have hp : 1 ≤ P := by linarith only [h]
  have p : 0 < P := zero_lt_one.trans_le hp
  have two : 10^500 ≤ P^2 := by
    have a := pow_le_pow_left₀ (by positivity) large 2
    rw [← pow_mul] at a
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide)).trans a
  have m' : m ≤ P^3 + 1 := by
    apply upper.trans
    apply add_le_add_left
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left small (pow_nonneg (by norm_num : (0:ℝ) ≤ 10) 500)).trans
      (mul_le_mul_of_nonneg_right two p.le)
  have h' : 2+4*m ≤ P^4 := by
    rw [pow_succ]
    linarith only [m',one_le_pow₀ (n:=3) hp,mul_le_mul_of_nonneg_left h (pow_nonneg p.le 3)]
  apply (mul_le_mul_of_nonneg_right h' (pow_nonneg p.le _)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ hp (by decide)

theorem model_error (large : 10^400 ≤ P) :
    100*(1/P^20000) ≤ 1/10^244 := by
  have hp : 1 ≤ P := by linarith only [hundred_le large]
  have p : 0 < P := zero_lt_one.trans_le hp
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ (large.trans (le_self_pow₀ hp (by decide)))
  rw [show (100:ℝ) = 10^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

set_option maxRecDepth 4096 in
theorem threshold (pos : 0 < W) (lower : 10^500*W ≤ m) :
    10000*(12*W) < m*(1/10^244)^2 := by
  have eq : 10^500*W*(1/10^244)^2 = 10^12*W := by
    rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,div_eq_iff (by positivity),
      mul_right_comm ((10:ℝ)^12),← pow_add]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right lower (sq_nonneg _))
  rw [eq]
  linarith only [pos]

theorem dimension {s : Scales} {d : ℕ} (hd : 0 < d) (dim : (d:ℝ) ≤ (s.a.Y:ℝ)^12) :
    Real.log (d:ℝ) ≤ 12*s.W := by
  have h := Real.log_le_log (by positivity) dim
  rw [Real.log_pow,s.logY] at h
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right s.Wp.le (by linarith only [Real.log_two_lt_d9])) (by norm_num))

end Chain

set_option maxRecDepth 4096 in
theorem chain_count {s : Scales} (large : 10^400 ≤ s.q)
    {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    (V : BallSystem G) (M : G → Matrix I I ℂ)
    (dim : (Fintype.card I:ℝ) ≤ (s.a.Y:ℝ)^12)
    (h : LocalModel (V.sets ((s.P:ℝ)^100000)) (1/(s.P:ℝ)^20000) M)
    (gap : Gap (V.sets ((s.P:ℝ)^100000)) (1/10^244) M) :
    ShortChains (V.sets ((s.P:ℝ)^100):Set G) (⌈10^500*s.W⌉₊) := by
  intro drops
  have p := large.trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P))
  have hi : (1:ℝ)/10^244 ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)) |>.trans_eq one_div_one
  have upper := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 10) 500) s.Wp.le)
  have h' := short_chain V M (by positivity) h gap (by positivity) hi (Chain.model_error p)
    _ (Chain.room p s.W_le_P upper.le) drops
  exact (Chain.threshold s.Wp (Nat.le_ceil _)).not_ge (h'.trans
    (mul_le_mul_of_nonneg_left (Chain.dimension Fintype.card_pos dim) (by norm_num)))

end BabaiDiameter.LogLog.Quantum
