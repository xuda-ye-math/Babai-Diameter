import BabaiDiameter.LogLog.QuantumSequentialSplit

/-! Prepending one measurement changes the expected score by at most
the history weight divided by the scale parameter. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}

omit [DecidableEq I] in
theorem sandwich (T H : Matrix I I ℂ) :
    (H*T*Hᴴ).opNorm ≤ mass H * T.opNorm := by
  have h := pow_le_pow_left₀ (opNorm_nonneg H) (opNorm_le_frobeniusNorm H) 2
  rw [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex] at h
  have a := (opNorm_mul_le (H*T) Hᴴ).trans
    (mul_le_mul_of_nonneg_right (opNorm_mul_le H T) (opNorm_nonneg _))
  rw [opNorm_conjTranspose,mul_right_comm,← sq] at a
  exact a.trans (mul_le_mul_of_nonneg_right h (opNorm_nonneg _))

omit [DecidableEq I] in
theorem score_le (op : A.opNorm ≤ 1) (T H : Matrix I I ℂ) :
    score A T H ≤ (Fintype.card I:ℝ) * (mass H * T.opNorm) := by
  apply (Complex.re_le_norm _).trans
  exact (trace_bound _).trans (mul_le_mul_of_nonneg_left
    ((opNorm_mul_le_right op _).trans (sandwich T H)) (Nat.cast_nonneg _))

theorem score_sub (A B T H : Matrix I I ℂ) :
    score A T H - (score A T (H * positive B) + score A T (H * negative B)) =
      score A (disturbance B T) H := by
  simp only [score,disturbance,conjTranspose_mul,pos_star,neg_star,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,trace_sub,trace_add,
    Complex.sub_re,Complex.add_re,Matrix.mul_assoc]

theorem score_loss (op : A.opNorm ≤ 1) (b : B.IsHermitian ∧ B.opNorm ≤ 1)
    (T H : Matrix I I ℂ) :
    score A T H - (score A T (H * positive B) + score A T (H * negative B)) ≤
      (Fintype.card I:ℝ)^2 * mass H * (B*T-T*B).opNorm := by
  rw [score_sub]
  apply (score_le op _ _).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (disturbance_op b T) (mass_nonneg H))
    (Nat.cast_nonneg (Fintype.card I))).trans_eq
  unfold bracket
  ring

private theorem loss_budget {P m d : ℝ} (pp : 1 ≤ P) (small : 2*d ≤ P)
    (hd : 0 ≤ d) (hm : 0 ≤ m) :
    d^2*m*(1/P^4) ≤ (1/P)*m := by
  have p := zero_lt_one.trans_le pp
  have d2 := (pow_le_pow_left₀ hd (by linarith : d ≤ P) 2).trans
    (pow_le_pow_right₀ pp (by decide : (2:ℕ) ≤ 3))
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hm
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) p,one_mul,pow_succ P 3]
  exact mul_le_mul_of_nonneg_right d2 p.le

variable {Z : Type} {μ : Law Z} {L T : Z → Matrix I I ℂ} {P : ℝ}

theorem expected_loss
    (sa : ∀ z ∈ μ.support, (L z).IsHermitian ∧ (L z).opNorm ≤ 1)
    (pp : 1 ≤ P) (small : 2*(Fintype.card I:ℝ) ≤ P)
    (comm : ∀ y ∈ μ.support, μ.ex (fun z => (L z*T y - T y*L z).opNorm) ≤ 1/P^4)
    (H : Matrix I I ℂ) (y : Z) (hy : y ∈ μ.support) :
    score (L y) (T y) H - (1/P) * mass H ≤
      μ.ex (fun z => score (L y) (T y) (H * positive (L z)) +
        score (L y) (T y) (H * negative (L z))) := by
  have l := μ.ex_mono_support
    (fun z hz => score_loss (sa y hy).2 (sa z hz) (T y) H)
  rw [Law.ex_sub,Law.ex_const,Law.ex_const_mul] at l
  have a := l.trans (mul_le_mul_of_nonneg_left (comm y hy)
    (mul_nonneg (sq_nonneg _) (mass_nonneg H)))
  exact sub_le_comm.mp (a.trans (loss_budget pp small (Nat.cast_nonneg _) (mass_nonneg H)))

end Sequential
end BabaiDiameter.LogLog.Quantum
