import BabaiDiameter.LogLog.PackingTransportBlocks

/-! Numerical budgets for the coupling, Hamming defect, and loss of the whole light set. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Transport
open Real Finset
open scoped Classical

variable {k d B M m n : ℝ}

theorem major (big : 10^30 ≤ k) (kb : k^2 ≤ B) : 10^30 ≤ B := by
  exact big.trans ((le_self_pow₀ (by linarith only [big] : 1 ≤ k) (by decide)).trans kb)

theorem room (big : 10^30 ≤ k) (kb : k^2 ≤ B) (huge : B^10000000 ≤ M) :
    k^120 ≤ M := by
  have bn : 1 ≤ B := by linarith only [major big kb]
  calc
    _ = (k^2)^60 := by rw [← pow_mul]
    _ ≤ B^60 := pow_le_pow_left₀ (sq_nonneg k) kb 60
    _ ≤ B^10000000 := pow_le_pow_right₀ bn (by decide)
    _ ≤ _ := huge

theorem mp (big : 10^30 ≤ k) (large : k^120 ≤ M) : 1 ≤ M :=
  (one_le_pow₀ (show 1 ≤ k by linarith only [big])).trans large

private theorem absorb (big : 10^30 ≤ k) {c : ℝ} (cl : c ≤ 12)
    {m : ℕ} (ml : m ≤ 50) : c*k^m ≤ k^120 := by
  have kn : 1 ≤ k := by linarith only [big]
  calc
    _ ≤ k*k^50 := mul_le_mul (cl.trans (by linarith only [big]))
      (pow_le_pow_right₀ kn ml) (pow_pos (zero_lt_one.trans_le kn) _).le (zero_le_one.trans kn)
    _ ≤ k^120 := by rw [← pow_succ']; exact pow_le_pow_right₀ kn (by decide)

theorem discard_cost (big : 10^30 ≤ k) (large : k^120 ≤ M) (dp : 0 < d)
    (nn : 0 ≤ n) (small : M*n ≤ d) : n*(8*k^4/d) ≤ 1/k^40 := by
  have kp : 0 < k := by linarith only [big]
  rw [← mul_div_assoc,div_le_div_iff₀ dp (pow_pos kp _),one_mul]
  have e : 8*k^44 ≤ M := (absorb big (by norm_num) (by decide)).trans large
  apply le_trans _ ((mul_le_mul_of_nonneg_right e nn).trans small)
  rw [show (44:ℕ) = 4+40 from rfl,pow_add]
  exact le_of_eq (by ring)

theorem counting_cost (big : 10^30 ≤ k) (large : k^120 ≤ M) (dp : 0 < d)
    (fit : d ≤ M*n) (cost : m*(1/(2*k^50*d)) ≤ 6/M^3) :
    m ≤ n/M := by
  have kp : 0 < k := by linarith only [big]
  have pos : 0 < M := zero_lt_one.trans_le (mp big large)
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (pow_pos pos _)] at cost
  have e : m*M^3 ≤ M*(M*n) := by
    refine cost.trans ?_
    rw [← mul_assoc,← mul_assoc,show (6:ℝ)*2 = 12 by norm_num]
    exact mul_le_mul ((absorb big le_rfl le_rfl).trans large) fit dp.le pos.le
  rw [le_div_iff₀ pos]
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  linarith only [e]

theorem two_bad (big : 10^30 ≤ k) (large : k^120 ≤ M) :
    1/M^3 + 1/M^3 ≤ 1/k^30 := by
  have kp : 0 < k := by linarith only [big]
  have pos := zero_lt_one.trans_le (mp big large)
  rw [← add_div,div_le_div_iff₀ (pow_pos pos _) (pow_pos kp _),one_mul]
  refine le_trans ?_ (le_self_pow₀ (mp big large) (by decide))
  exact (absorb big (by norm_num) (by decide)).trans large

set_option maxRecDepth 4096 in
theorem diameter (big : 10^30 ≤ k) (large : k^120 ≤ M) :
    1/M^1000 + 1/k^120 + 1/M^1000 ≤ 1/k^30 := by
  have kp : 0 < k := by linarith only [big]
  have e : 1/M^1000 ≤ 1/k^120 := one_div_le_one_div_of_le (pow_pos kp _)
    (large.trans (le_self_pow₀ (mp big large) (by decide)))
  have le : 3/k^120 ≤ 1/k^30 := by
    rw [div_le_div_iff₀ (pow_pos kp _) (pow_pos kp _),one_mul]
    exact absorb big (by norm_num) (by decide)
  rw [← mul_one_div 3] at le
  linarith only [e,le]

end BabaiDiameter.LogLog.Packing.Transport
