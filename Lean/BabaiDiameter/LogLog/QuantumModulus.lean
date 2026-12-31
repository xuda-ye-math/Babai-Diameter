import BabaiDiameter.LogLog.QuantumState

/-! A tangent at the common scale δ/n gives the sharp density-dependent
modulus after summing the coordinate estimates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Real

private theorem mul_log_mono {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) :
    x * log x ≤ x * log y := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp
  exact mul_le_mul_of_nonneg_left (log_le_log h le) hx

private theorem inc {x y : ℝ} (hy : 0 ≤ y) (le : y ≤ x) :
    negMulLog x - negMulLog y ≤ negMulLog (x-y) := by
  simp only [negMulLog_def]
  linarith only [mul_log_mono hy le,mul_log_mono (sub_nonneg.mpr le) (sub_le_self x hy)]

private theorem dec {x y M : ℝ} (hx : 0 ≤ x) (le : x ≤ y) (hi : y ≤ M) :
    negMulLog x - negMulLog y ≤ (y-x)*log M + (y-x) := by
  rcases (hx.trans le).eq_or_lt with h|p
  · have e := le_antisymm (le.trans_eq h.symm) hx
    rw [e,← h]
    simp
  have t := negMulLog_tangent hx p
  rw [negMulLog_def] at t ⊢
  linarith only [t,mul_le_mul_of_nonneg_left (log_le_log p hi) (sub_nonneg.mpr le)]

theorem scalar_modulus {x y M τ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : y ≤ M) (hp : 0 < τ) :
    negMulLog x - negMulLog y ≤ (y-x)*log M + τ + |x-y| * (log M - log τ) := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [inc hy h,negMulLog_tangent (sub_nonneg.mpr h) hp,h]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have t := negMulLog_tangent (sub_nonneg.mpr h) hp
    rw [negMulLog_def] at t
    linarith only [dec hx h hi,t,mul_log_mono (sub_nonneg.mpr h)
      ((sub_le_self y hx).trans hi)]

theorem diagonal_modulus {ι : Type*} [Fintype ι] {a b : ι → ℝ} {M δ : ℝ}
    (ap : ∀ i, 0 ≤ a i) (bp : ∀ i, 0 ≤ b i) (hi : ∀ i, b i ≤ M)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1)
    (dist : ∑ i, |a i - b i| ≤ δ) (dp : 0 < δ) (d1 : δ ≤ 1) :
    (∑ i, negMulLog (a i)) - (∑ i, negMulLog (b i)) ≤
      δ * log (exp 1 * (Fintype.card ι:ℝ) * M / δ) := by
  let n : ℝ := Fintype.card ι
  have nm : 1 ≤ n*M := by
    simpa only [sb,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i))
  have np : 0 < n := by
    apply lt_of_le_of_ne (Nat.cast_nonneg _)
    intro h
    change 0 = n at h
    rw [← h, zero_mul] at nm
    linarith
  have mp : 0 < M := pos_of_mul_pos_right (zero_lt_one.trans_le nm) np.le
  have p := div_pos dp np
  have lo : δ/n ≤ M := (div_le_iff₀' np).mpr (d1.trans nm)
  have coeff := sub_nonneg.mpr (log_le_log p lo)
  have price := mul_le_mul_of_nonneg_right dist coeff
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ => scalar_modulus (ap i) (bp i) (hi i) p).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_sub_distrib,sa,sb,sub_self,zero_mul,zero_add,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul]
  change n * (δ / n) + _ ≤ δ * log (exp 1 * n * M / δ)
  rw [mul_div_cancel₀ _ np.ne',log_div (by positivity) dp.ne',log_mul (by positivity) mp.ne',
    log_mul (exp_pos _).ne' np.ne',log_exp]
  rw [log_div dp.ne' np.ne'] at price ⊢
  linarith only [price]

theorem coarse_modulus {n δ : ℝ} (hn : 1 ≤ n) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    δ * log (exp 1 * n * 1 / δ) ≤ n * δ * log (exp 1 / δ) := by
  rcases d0.eq_or_lt with h|p
  · subst δ; simp
  have np := zero_lt_one.trans_le hn
  rw [mul_one,log_div (by positivity) p.ne',log_mul (exp_pos _).ne' np.ne',
    log_div (exp_pos _).ne' p.ne',log_exp]
  have aux := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) (log_nonpos d0 d1)
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos np) d0,
    mul_nonpos_of_nonneg_of_nonpos d0 aux]

end BabaiDiameter.LogLog.Quantum
