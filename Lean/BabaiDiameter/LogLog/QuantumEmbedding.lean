import BabaiDiameter.LogLog.QuantumRounding

/-! Matrix coefficients and states carried by the rounded subspace. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J : Type} [Fintype I] [Fintype J] {B : ℕ}
  {ρ : Matrix I I ℂ} {E : Matrix (I × Fin B) (I × Fin B) ℂ}
  {W : Matrix (I × Fin B) J ℂ}

omit [Fintype I] in
theorem left_slices (E : Matrix (I × J) (I × J) ℂ) :
    leftMarginal E = ∑ j, E.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
  ext i k
  simp only [leftMarginal,of_apply,Matrix.sum_apply,submatrix_apply]

omit [Fintype I] in
theorem left_mono {A B : Matrix (I × J) (I × J) ℂ} (h : A ≤ B) :
    leftMarginal A ≤ leftMarginal B := by
  rw [left_slices,left_slices]
  exact Finset.sum_le_sum fun _ _ => submatrix_le_submatrix h _

omit [Fintype I] in
theorem left_smul (c : ℝ) (A : Matrix (I × J) (I × J) ℂ) :
    leftMarginal (c • A) = c • leftMarginal A := by
  ext i k
  simp only [leftMarginal,of_apply,Matrix.smul_apply,Finset.smul_sum]

theorem left_state_of_state {A : Matrix (I × J) (I × J) ℂ} (h : State A) :
    State (leftMarginal A) := by
  obtain ⟨M,e⟩ := factor_exists h.1
  rw [e] at h ⊢
  exact left_factor_state h

theorem compression_trace (rangeW : W * Wᴴ = E) (L : Matrix I I ℂ) :
    (Wᴴ * copies B L * W).trace = (leftMarginal E * L).trace := by
  rw [trace_mul_cycle,rangeW,trace_mul_comm E,copies,trace_left,trace_mul_comm]

theorem compression_pair (W : Matrix (I × Fin B) J ℂ) (ω : Matrix J J ℂ) (L : Matrix I I ℂ) :
    (leftMarginal (W * ω * Wᴴ) * L).trace = (ω * (Wᴴ * copies B L * W)).trace := by
  rw [trace_mul_comm,← trace_left,copies,← Matrix.mul_assoc,trace_mul_cycle,trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm W]
  simp only [Matrix.mul_assoc]

variable [DecidableEq I]

theorem rounding_trace (s : State ρ) (proj : IsStarProjection E)
    (marg : leftMarginal E ≤ (B:ℝ) • ρ) (rank : B ≤ E.rank + 2*Fintype.card I)
    (rangeW : W * Wᴴ = E) (L : Matrix I I ℂ) (hl : L ∈ unitaryGroup I ℂ) :
    ‖(Wᴴ * copies B L * W).trace‖ ≤
      (B:ℝ) * ‖(ρ * L).trace‖ + 2*Fintype.card I := by
  let T := (B:ℝ) • ρ - leftMarginal E
  have p : T.PosSemidef := Matrix.le_iff.mp marg
  have e : (leftMarginal E * L).trace = (B:ℝ) • (ρ * L).trace - (T * L).trace := by
    unfold T
    rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,sub_sub_cancel]
  have bound : ‖(T * L).trace‖ ≤ 2 * (Fintype.card I:ℝ) := by
    rw [trace_mul_comm]
    apply (norm_trace_mul_le_traceNorm (opNorm_le_one_of_unitary hl) _).trans
    rw [p.traceNorm_eq,RCLike.re_to_complex]
    unfold T
    rw [trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,s.re,mul_one,
      projection_left_trace proj]
    have h : (B:ℝ) ≤ E.rank + 2 * (Fintype.card I:ℝ) := by exact_mod_cast rank
    linarith
  rw [compression_trace rangeW,e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg B)]
  exact add_le_add_right bound _

theorem rounding_kernel (marg : leftMarginal E ≤ (B:ℝ) • ρ) (rangeW : W * Wᴴ = E)
    (L : Matrix I I ℂ) :
    ((copies B L - 1) * W).opNorm^2 ≤ (B:ℝ) * (ρ * (L-1)ᴴ * (L-1)).trace.re := by
  let T := L-1
  have gram : ((copies B L - 1) * W)ᴴ * ((copies B L - 1) * W) =
      Wᴴ * copies B (Tᴴ * T) * W := by
    have eq : copies B L - 1 = copies B T := by
      rw [← copies.id (I:=I) B, copies.sub]
    rw [eq,conjTranspose_mul,copies.star,← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ,copies.mul]
  apply (pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_le_frobeniusNorm _) 2).trans
  rw [frobeniusNorm_sq_eq_re_trace,gram,compression_trace rangeW,RCLike.re_to_complex]
  have h := (posSemidef_conjTranspose_mul_self T).re_trace_mul_le_of_le marg
  rw [trace_mul_comm (Tᴴ * T),trace_mul_comm (Tᴴ * T),Matrix.smul_mul,trace_smul,
    RCLike.re_to_complex,RCLike.re_to_complex,Complex.smul_re,smul_eq_mul] at h
  rw [Matrix.mul_assoc ρ]
  exact h

variable [DecidableEq J] [Nonempty J]

omit [DecidableEq I] in
theorem rounding_state (s : State ρ) (marg : leftMarginal E ≤ (B:ℝ) • ρ)
    (iso : Wᴴ * W = 1) (rangeW : W * Wᴴ = E)
    {ω : Matrix J J ℂ} (state : State ω) {C : ℝ} (hc : 0 ≤ C)
    (flat : ω ≤ (C / Fintype.card J) • 1) (size : B ≤ 2*Fintype.card J) :
    let σ := leftMarginal (W * ω * Wᴴ)
    State σ ∧ σ ≤ (2*C) • ρ ∧
      ∀ L : Matrix I I ℂ, (σ * L).trace = (ω * (Wᴴ * copies B L * W)).trace := by
  have q : State (W * ω * Wᴴ) := by
    refine ⟨state.1.mul_mul_conjTranspose_same _,?_⟩
    rw [trace_mul_cycle,iso,Matrix.one_mul,state.2]
  refine ⟨left_state_of_state q,?_,compression_pair W ω⟩
  have b := left_mono (mul_mul_conjTranspose_le flat W)
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,rangeW,left_smul] at b
  apply (b.trans (smul_le_smul_of_nonneg_left marg (by positivity))).trans
  rw [smul_smul]
  apply smul_le_smul_of_nonneg_right _ s.1.nonneg
  have t : (B:ℝ) ≤ 2*(Fintype.card J:ℝ) := by exact_mod_cast size
  apply (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ C / (Fintype.card J:ℝ))).trans_eq
  field_simp

end BabaiDiameter.LogLog.Quantum
