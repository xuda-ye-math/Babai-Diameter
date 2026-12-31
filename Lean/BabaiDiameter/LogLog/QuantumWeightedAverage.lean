import BabaiDiameter.LogLog.QuantumWeightedComm
import BabaiDiameter.LogLog.QuantumWeightedOverlap

/-! Average over a common conjugating letter after the block expansion.
There are k² blocks and the compression has a factor of 1/k. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype κ] [Nonempty κ] {u L : ℝ}

private theorem commute_sum (f g : κ → κ × κ → ℝ)
    (lower : ∀ e, L ≤ (Fintype.card κ:ℝ)⁻¹ * ∑ p, f e p)
    (diff : ∀ e p, f e p - g e p ≤ 3*u) :
    L ≤ (Fintype.card κ:ℝ)⁻¹ * (∑ p, (Fintype.card κ:ℝ)⁻¹ * ∑ e, g e p) +
      3 * Fintype.card κ * u := by
  have k : 0 < (Fintype.card κ:ℝ) := by positivity
  have step (e : κ) :
      L ≤ (Fintype.card κ:ℝ)⁻¹ * (∑ p, g e p) + 3 * Fintype.card κ * u := by
    refine (lower e).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p _ => sub_le_iff_le_add'.mp (diff e p)) (by positivity)).trans_eq ?_)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_prod,Nat.cast_mul]
    field_simp
  have h := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => step e
  rw [Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ k).mp
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ k.ne',one_mul]
  exact h

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ] {X Y : κ → Matrix ι ι ℂ}
  {Q : Matrix (κ × ι) (κ × ι) ℂ} {σ : Matrix (ι × ι) (ι × ι) ℂ}

theorem weighted_average (ux : ∀ a, X a ∈ unitaryGroup ι ℂ)
    (uy : ∀ a, Y a ∈ unitaryGroup ι ℂ) (hs : State σ)
    (cx : ∀ a, (Q * ((1:Matrix κ κ ℂ) ⊗ₖ X a) - ((1:Matrix κ κ ℂ) ⊗ₖ X a) * Q).opNorm ≤ u)
    (cy : ∀ a, (Q * ((1:Matrix κ κ ℂ) ⊗ₖ Y a) - ((1:Matrix κ κ ℂ) ⊗ₖ Y a) * Q).opNorm ≤ u)
    (lower : ∀ e, L ≤ (σ * compressed (fun a => (Y e)ᴴ * X a * Y e) Q).trace.re) :
    L ≤ (Fintype.card κ:ℝ)⁻¹ *
      (∑ b, ∑ a, (σ * (testBlock Q b a * Wavg X Y b a)).trace.re) +
      3 * Fintype.card κ * u := by
  let f (e : κ) (p : κ × κ) :=
    (σ * ((R X Y e p.1)ᴴ * testBlock Q p.1 p.2 * R X Y e p.2)).trace.re
  let g (e : κ) (p : κ × κ) :=
    (σ * (testBlock Q p.1 p.2 * W X Y e p.1 p.2)).trace.re
  have h (e : κ) : L ≤ (Fintype.card κ:ℝ)⁻¹ * ∑ p, f e p := by
    simpa only [f,R,Fintype.sum_prod_type,compressed_blocks,Matrix.mul_smul,
      Matrix.mul_sum,trace_smul,trace_sum,Complex.smul_re,Complex.re_sum,smul_eq_mul] using lower e
  have r := commute_sum f g h (fun e p => weighted_term ux uy cx cy hs e p.1 p.2)
  simpa only [g,Fintype.sum_prod_type,Wavg,Matrix.mul_smul,Matrix.mul_sum,trace_smul,
    trace_sum,Complex.smul_re,Complex.re_sum,smul_eq_mul] using r

end BabaiDiameter.LogLog.Quantum
