import BabaiDiameter.LogLog.QuantumWeightedAverage
import BabaiDiameter.LogLog.QuantumWeightedSquares

/-! Weighted trace bound for a single position. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

private theorem root_scale {k C m : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (hm : 0 ≤ m) :
    k⁻¹ * (Real.sqrt (C * Real.sqrt k + k*m) * Real.sqrt (3*k)) =
      Real.sqrt (3*C / Real.sqrt k + 3*m) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp
  linear_combination C * Real.sq_sqrt hk.le

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {X Y : κ → Matrix ι ι ℂ} {τ : Law (Matrix ι ι ℂ)}
  {σ E : Matrix (ι × ι) (ι × ι) ℂ} {Q : Matrix (κ × ι) (κ × ι) ℂ}
  {C η u v : ℝ}
  (ux : ∀ a, X a ∈ unitaryGroup ι ℂ) (uy : ∀ a, Y a ∈ unitaryGroup ι ℂ)
  (supp : ∀ U ∈ τ.support, U ∈ unitaryGroup ι ℂ)
include ux uy supp

theorem weighted_upper (hc : 1 ≤ C) (hs : State σ) (pe : 0 ≤ E)
    (dom : σ ≤ C • choi τ + E)
    (coeff : ∀ a b e f, a ≠ b → e ≠ f →
      ‖(σ * (W X Y e b a)ᴴ * W X Y f b a).trace‖ ≤ 1 / (Fintype.card κ:ℝ))
    (pos : 0 ≤ Q) (ub : Q ≤ 1)
    (small : Q.trace.re ≤ (Fintype.card ι:ℝ) * Real.sqrt (Fintype.card κ)) :
    (Fintype.card κ:ℝ)⁻¹ * (∑ b, ∑ a, (σ * (testBlock Q b a * Wavg X Y b a)).trace.re) ≤
      Real.sqrt (3*C / Real.sqrt (Fintype.card κ) + 3*E.trace.re) := by
  have c := zero_le_one.trans hc
  have p : 0 ≤ E.trace.re := (nonneg_iff_posSemidef.mp pe).re_trace_nonneg
  have left := testBlock_bound pos ub small (choi_leftMarginal supp) pe dom c
  have right := overlap_bound ux uy hs coeff
  have h := weighted_cauchy hs (fun j : κ × κ => testBlock Q j.1 j.2)
    (fun j => Wavg X Y j.1 j.2)
  simp only [Fintype.sum_prod_type] at h
  rw [← root_scale (k:=(Fintype.card κ:ℝ)) (by positivity) c p]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt left) (Real.sqrt_le_sqrt right)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem weighted (_k2 : 2 ≤ (Fintype.card κ:ℝ)) (_hu : 0 ≤ u) (_hv : 0 ≤ v)
    (_hη : 0 ≤ η) (hc : 1 ≤ C) (hs : State σ) (pe : 0 ≤ E)
    (dom : σ ≤ C • choi τ + E)
    (coeff : ∀ a b e f, a ≠ b → e ≠ f →
      ‖(σ * (W X Y e b a)ᴴ * W X Y f b a).trace‖ ≤ 1 / (Fintype.card κ:ℝ))
    (pos : 0 ≤ Q) (ub : Q ≤ 1)
    (small : Q.trace.re ≤ (Fintype.card ι:ℝ) * Real.sqrt (Fintype.card κ))
    (mass : 1 - 2*η ≤ (Q * omegaState X (choi τ)).trace.re)
    (cx : ∀ a, (Q * ((1:Matrix κ κ ℂ) ⊗ₖ X a) - ((1:Matrix κ κ ℂ) ⊗ₖ X a) * Q).opNorm ≤ u)
    (cy : ∀ a, (Q * ((1:Matrix κ κ ℂ) ⊗ₖ Y a) - ((1:Matrix κ κ ℂ) ⊗ₖ Y a) * Q).opNorm ≤ u)
    (near : ∀ e, (sharp (Y e) * choi τ * (sharp (Y e))ᴴ - choi τ).traceNorm ≤ v) :
    1 - 2*C*η - C*(u+v) - E.trace.re ≤
      Real.sqrt (3*C / Real.sqrt (Fintype.card κ) + 3*E.trace.re) +
        3 * Fintype.card κ * u := by
  have low (e : κ) := weighted_lower ux (uy e) (choi_state supp) hs pe dom hc pos ub
    mass (cy e) (near e)
  have high := weighted_upper ux uy supp hc hs pe dom coeff pos ub small
  exact (weighted_average ux uy hs cx cy low).trans (add_le_add_left high _)

end BabaiDiameter.LogLog.Quantum
