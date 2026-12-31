import BabaiDiameter.LogLog.QuantumWeightedLower

/-! Control of the other square sum uses the maximally mixed marginal
of the reference state. Cauchy–Schwarz pairs the two families of blocks. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι]

theorem weighted_cauchy {J : Type*} [Fintype J] {σ : Matrix ι ι ℂ} (hs : State σ)
    (T F : J → Matrix ι ι ℂ) :
    ∑ j, (σ * (T j * F j)).trace.re ≤
      Real.sqrt (∑ j, (σ * (T j * (T j)ᴴ)).trace.re) *
      Real.sqrt (∑ j, (σ * ((F j)ᴴ * F j)).trace.re) := by
  obtain ⟨M,em⟩ := factor_exists hs.1
  have pair (P R : Matrix ι ι ℂ) : (σ * (P * R)).trace = (Mᴴ * P * (R * M)).trace := by
    rw [em,Matrix.mul_assoc,trace_mul_comm M]
    simp only [Matrix.mul_assoc]
  have left (j : J) : (Mᴴ * T j).frobeniusNorm ^ 2 = (σ * (T j * (T j)ᴴ)).trace.re := by
    rw [gram_frobenius,conjTranspose_mul,conjTranspose_conjTranspose,pair]
  have right (j : J) : (F j * M).frobeniusNorm ^ 2 = (σ * ((F j)ᴴ * F j)).trace.re := by
    rw [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex,conjTranspose_mul,pair]
  have bound := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j => (Mᴴ * T j).frobeniusNorm) (fun j => (F j * M).frobeniusNorm)
  simp only [left,right] at bound
  refine (Finset.sum_le_sum fun j _ => ?_).trans bound
  rw [pair]
  exact (Complex.re_le_norm _).trans (norm_trace_mul_le_frobeniusNorm _ _)

variable [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Q : Matrix (κ × ι) (κ × ι) ℂ}
  {ρ σ E : Matrix (ι × ι) (ι × ι) ℂ} {C : ℝ}

theorem testBlock_sum_le (pos : 0 ≤ Q) (ub : Q ≤ 1) :
    rightMarginal (Q * Qᴴ) ⊗ₖ (1:Matrix ι ι ℂ) ≤
      (Fintype.card κ:ℝ) • (1:Matrix (ι × ι) (ι × ι) ℂ) := by
  have p := nonneg_iff_posSemidef.mp pos
  have b := (p.mul_self_le ub).trans ub
  rw [p.isHermitian.eq]
  apply (kronecker_le_kronecker_right (right_le_card b) Matrix.PosSemidef.one).trans_eq
  rw [smul_kronecker,one_kronecker_one]

theorem marginal_square [Nonempty ι] (pos : 0 ≤ Q) (ub : Q ≤ 1)
    (small : Q.trace.re ≤ (Fintype.card ι:ℝ) * Real.sqrt (Fintype.card κ))
    (marg : leftMarginal ρ = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) :
    (ρ * (rightMarginal (Q * Qᴴ) ⊗ₖ (1:Matrix ι ι ℂ))).trace.re ≤ Real.sqrt (Fintype.card κ) := by
  have p := nonneg_iff_posSemidef.mp pos
  rw [trace_mul_comm,trace_left,marg,card_smul,Matrix.mul_smul,Matrix.mul_one,trace_smul,
    Complex.smul_re,smul_eq_mul,trace_right,p.isHermitian.eq,inv_mul_le_iff₀ (by positivity)]
  exact (re_trace_le_re_trace (p.mul_self_le ub)).trans small

theorem testBlock_bound [Nonempty ι] (pos : 0 ≤ Q) (ub : Q ≤ 1)
    (small : Q.trace.re ≤ (Fintype.card ι:ℝ) * Real.sqrt (Fintype.card κ))
    (marg : leftMarginal ρ = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ))
    (pe : 0 ≤ E) (dom : σ ≤ C • ρ + E) (hc : 0 ≤ C) :
    ∑ b, ∑ a, (σ * (testBlock Q b a * (testBlock Q b a)ᴴ)).trace.re ≤
      C * Real.sqrt (Fintype.card κ) + Fintype.card κ * E.trace.re := by
  have pn : 0 ≤ rightMarginal (Q * Qᴴ) ⊗ₖ (1:Matrix ι ι ℂ) := by
    rw [← sum_testBlock]
    exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg
  simp only [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,sum_testBlock]
  apply (dominated_test pn dom).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (marginal_square pos ub small marg) hc)
    ((nonneg_iff_posSemidef.mp pe).re_trace_mul_le_of_le_smul_one (testBlock_sum_le pos ub))

end BabaiDiameter.LogLog.Quantum
