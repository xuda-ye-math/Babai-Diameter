import BabaiDiameter.LogLog.CentralStep

/-! Second moment of a commutator in a compressed unitary representation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Weak

variable {G I J X : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {A B T Z : Matrix I I ℂ}

theorem op_sub_one (u : A ∈ unitaryGroup I ℂ) : (A-1).opNorm ≤ 2 := by
  refine (opNorm_sub_le _ _).trans ?_
  exact (add_le_add (opNorm_le_one_of_unitary u) opNorm_one_le).trans_eq (by norm_num)

theorem energy (u : A ∈ unitaryGroup I ℂ) :
    (A-1).frobeniusNorm^2 ≤ 4*(Fintype.card I:ℝ) := by
  have e := (frobeniusNorm_le_opNorm_mul_sqrt_card (A-1)).trans
    (mul_le_mul_of_nonneg_right (op_sub_one u) (Real.sqrt_nonneg _))
  apply (pow_le_pow_left₀ (frobeniusNorm_nonneg _) e 2).trans_eq
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem normal (u : A ∈ unitaryGroup I ℂ) :
    (A-1)ᴴ*(A-1) = (A-1)*(A-1)ᴴ := by
  have l : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp u
  have r : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp u
  rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_one,l,r]
  abel

theorem trace_cost (ps : 0 ≤ Z) (op : T.opNorm ≤ 2) :
    (T*Z*Tᴴ).trace.re ≤ 4*Z.trace.re := by
  have pos := nonneg_iff_posSemidef.mp ps
  have e := (frobeniusNorm_mul_le_opNorm_mul T Z.sqrt).trans
    (mul_le_mul_of_nonneg_right op (frobeniusNorm_nonneg _))
  have h := pow_le_pow_left₀ (frobeniusNorm_nonneg _) e 2
  rw [mul_pow,frobeniusNorm_sq_eq_re_trace,frobeniusNorm_sq_eq_re_trace,
    conjTranspose_mul,conjTranspose_sqrt,pos.sqrt_mul_self,trace_mul_comm (Z.sqrt*Tᴴ),
    ← Matrix.mul_assoc,Matrix.mul_assoc T Z.sqrt Z.sqrt,pos.sqrt_mul_self,
    RCLike.re_to_complex,RCLike.re_to_complex] at h
  norm_num at h
  exact h

theorem sandwich {s : ℝ} (ps : 0 ≤ Z) (op : T.opNorm ≤ 2) (le : B ≤ s • (1:Matrix I I ℂ)+Z) :
    (T*B*Tᴴ).trace.re ≤ s*T.frobeniusNorm^2 + 4*Z.trace.re := by
  have h := ((Matrix.le_iff.mp le).mul_mul_conjTranspose_same T).re_trace_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub,RCLike.re_to_complex,Complex.sub_re] at h
  refine (sub_nonneg.mp h).trans ?_
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    trace_add,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,trace_mul_comm T,
    ← RCLike.re_to_complex,← frobeniusNorm_sq_eq_re_trace]
  exact add_le_add_right (trace_cost ps op) _

theorem average_left (μ : Law X) (B : X → Matrix I I ℂ) {s : ℝ} (ps : 0 ≤ Z) (op : T.opNorm ≤ 2)
    (le : mean μ (fun i => B i * (B i)ᴴ) ≤ s • (1:Matrix I I ℂ)+Z) :
    μ.ex (fun i => (T*B i).frobeniusNorm^2) ≤ s*T.frobeniusNorm^2+4*Z.trace.re := by
  refine le_trans (le_of_eq ?_) (sandwich ps op le)
  rw [← mean_conj]
  simp only [mean,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    Law.ex_eq_sum_support]
  apply sum_congr rfl
  intro i _
  rw [frobeniusNorm_sq_eq_re_trace,trace_mul_comm,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc T,RCLike.re_to_complex]

theorem average_right (μ : Law X) (A : X → Matrix I I ℂ) (unit : ∀ i, A i ∈ unitaryGroup I ℂ)
    {s : ℝ} (ps : 0 ≤ Z) (op : T.opNorm ≤ 2)
    (le : mean μ (fun i => (A i-1) * (A i-1)ᴴ) ≤ s • (1:Matrix I I ℂ)+Z) :
    μ.ex (fun i => ((A i-1)*T).frobeniusNorm^2) ≤ s*T.frobeniusNorm^2+4*Z.trace.re := by
  have h := average_left μ (fun i => (A i-1)ᴴ) ps
    ((opNorm_conjTranspose T).trans_le op) (s := s) (by
      simp only [conjTranspose_conjTranspose,normal (unit _)]
      exact le)
  simpa only [← conjTranspose_mul,frobeniusNorm_conjTranspose] using h

end Weak
end BabaiDiameter.LogLog.Bridge
