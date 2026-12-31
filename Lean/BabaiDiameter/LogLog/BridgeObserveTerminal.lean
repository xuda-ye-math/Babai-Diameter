import BabaiDiameter.LogLog.BridgeObserveStep

/-! Applying the proxy inequality at the terminal empirical average. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

variable {d : ℕ} {ι : Type} [Fintype ι] {μ : Law ι} {b : ι → E d} {q : ℝ}

def penalty (q n : ℝ) := 64*q*n^2

theorem scaled_change (h : Proxy μ b q) (qp : 0 < q)
    {n : ℝ} (np : 0 < n) (X : Op d) (xn : ‖X‖ ≤ 4*n)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    μ.ex (fun i => p i * ‖X (b i)‖^2) ≤
      penalty q n * (μ.ex (fun i => p i * log (p i)) - μ.ex p + 1) +
      2*q * hs2 X * μ.ex p := by
  have op : ‖n⁻¹ • X‖ ≤ 4 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr np.le), inv_mul_le_iff₀ np,mul_comm]
    exact xn
  have a := h.change qp _ op p hp
  simp only [smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hs2_smul,
    inv_pow] at a
  simp_rw [mul_left_comm _ ((n^2)⁻¹) _,Law.ex_const_mul] at a
  rw [inv_mul_le_iff₀ (sq_pos_of_pos np)] at a
  apply a.trans_eq
  unfold penalty
  field_simp
  ring

theorem terminal (h : Proxy μ b q) (qp : 0 < q)
    {n : ℝ} (np : 0 < n) (X : Op d) (xn : ‖X‖ ≤ 4*n)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    μ.ex (fun i => payoff q (penalty q n) (b i) X (p i) 0) ≤ penalty q n := by
  have e (i : ι) : payoff q (penalty q n) (b i) X (p i) 0 =
      p i * ‖X (b i)‖^2 - 2*q*hs2 X*p i - penalty q n*(p i * log (p i)-p i) := by
    unfold payoff score
    ring
  simp only [e,Law.ex_sub,Law.ex_const_mul]
  linarith only [scaled_change h qp np X xn p hp]

end Observation

end BabaiDiameter.LogLog.Bridge
