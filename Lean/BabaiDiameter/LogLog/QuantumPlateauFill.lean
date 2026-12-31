import BabaiDiameter.LogLog.QuantumPlateauGrowth

/-! Compress a translated state and return its missing mass to the
initial state. This affine correction avoids normalizing separately at
every group element. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Plateau

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B U : Matrix ι ι ℂ}

variable {E σ : Matrix ι ι ℂ} {d L ε : ℝ}

omit [DecidableEq ι] in
def spill (E A : Matrix ι ι ℂ) : ℝ := 1 - (E*A*E).trace.re

omit [DecidableEq ι] in
def fill (E σ A : Matrix ι ι ℂ) := E*A*E + spill E A • σ

omit [DecidableEq ι] in
theorem sandwich (proj : IsStarProjection E) (ha : State A) : (E*A*E).PosSemidef := by
  simpa only [proj.isHermitian.eq] using ha.1.mul_mul_conjTranspose_same E

theorem spill_bounds (proj : IsStarProjection E) (ha : State A) :
    0 ≤ spill E A ∧ spill E A ≤ 1 := by
  have upper := ha.1.re_trace_mul_le_of_le proj.le_one
  rw [Matrix.mul_one,RCLike.re_to_complex,RCLike.re_to_complex,ha.re] at upper
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (Complex.nonneg_iff.mp
    (sandwich proj ha).trace_nonneg).1⟩
  rw [trace_mul_cycle,proj.mul_self,trace_mul_comm]
  exact upper

theorem fill_state (proj : IsStarProjection E) (st : State σ) (ha : State A) :
    State (fill E σ A) := by
  have h := sandwich proj ha
  refine ⟨h.add (st.1.smul (spill_bounds proj ha).1),?_⟩
  rw [fill,trace_add,trace_smul,st.2,Complex.real_smul,mul_one]
  have im := (Complex.nonneg_iff.mp h.trace_nonneg).2
  apply Complex.ext
  · rw [Complex.add_re,Complex.ofReal_re,Complex.one_re,spill]
    ring
  rw [Complex.add_im,← im,Complex.ofReal_im,Complex.one_im,add_zero]

omit [DecidableEq ι] in
theorem fill_support (proj : IsStarProjection E) (supp : E*σ=σ) (A : Matrix ι ι ℂ) :
    E*fill E σ A = fill E σ A := by
  rw [fill,Matrix.mul_add,Matrix.mul_smul,supp,← Matrix.mul_assoc E (E*A),
    ← Matrix.mul_assoc E E,proj.mul_self]

omit [DecidableEq ι] in
theorem fill_initial (proj : IsStarProjection E) (st : State σ) (supp : E*σ=σ) :
    fill E σ σ = σ := by
  have right := congrArg Matrix.conjTranspose supp
  rw [conjTranspose_mul,proj.isHermitian.eq,st.1.isHermitian.eq] at right
  rw [fill,spill,supp,right,st.re,sub_self,zero_smul,add_zero]

theorem fill_norm (proj : IsStarProjection E) (ha : State A) (op : A.opNorm = σ.opNorm) :
    (fill E σ A).opNorm ≤ 2*σ.opNorm := by
  obtain ⟨lo,hi⟩ := spill_bounds proj ha
  have first := (opNorm_mul_le_left (E*A) proj.opNorm_le_one).trans
    ((opNorm_mul_le_right proj.opNorm_le_one A).trans_eq op)
  rw [fill,two_mul]
  apply (opNorm_add_le _ _).trans
  rw [opNorm_real_smul,abs_of_nonneg lo]
  exact add_le_add first (mul_le_of_le_one_left (opNorm_nonneg _) hi)

theorem fill_close (proj : IsStarProjection E) (st : State σ) (ha : State A)
    (near : (A-E*A).traceNorm ≤ ε) : (fill E σ A - A).traceNorm ≤ 4*ε := by
  have right : (A-A*E).traceNorm ≤ ε := by
    rw [← traceNorm_conjTranspose,conjTranspose_sub,conjTranspose_mul,
      proj.isHermitian.eq,ha.1.isHermitian.eq]
    exact near
  have loss : (A-E*A*E).traceNorm ≤ 2*ε := by
    apply (traceNorm_sub_le_add_sub _ (E*A) _).trans
    rw [Matrix.mul_assoc E A E,← Matrix.mul_sub,two_mul]
    exact add_le_add near ((traceNorm_mul_le_opNorm_mul E (A-A*E)).trans
      ((mul_le_of_le_one_left (traceNorm_nonneg _) proj.opNorm_le_one).trans right))
  have cost : spill E A ≤ 2*ε := by
    have k := (Complex.re_le_norm _).trans ((norm_trace_le_traceNorm _).trans loss)
    rw [trace_sub,Complex.sub_re,ha.re] at k
    exact k
  rw [fill,add_sub_right_comm]
  apply (traceNorm_add_le _ _).trans
  rw [traceNorm_sub_comm,traceNorm_real_smul,abs_of_nonneg (spill_bounds proj ha).1,
    st.traceNorm_eq,mul_one]
  linarith only [loss,cost]

theorem translate_close (proj : IsStarProjection E) (st : State σ)
    (hu : U ∈ unitaryGroup ι ℂ)
    (leak : ((1-E)*U*σ.sqrt).frobeniusNorm ≤ ε) :
    (fill E σ (U*σ*Uᴴ) - U*σ*Uᴴ).traceNorm ≤ 4*ε := by
  apply fill_close proj st (st.conj hu)
  have gramEq : U*σ.sqrt*(U*σ.sqrt)ᴴ = U*σ*Uᴴ := by
    rw [conjTranspose_mul,conjTranspose_sqrt,← Matrix.mul_assoc,
      Matrix.mul_assoc U σ.sqrt,st.1.sqrt_mul_self]
  have norm := gram_norm (show State (U*σ.sqrt*(U*σ.sqrt)ᴴ) by rw [gramEq]; exact st.conj hu)
  rw [← Matrix.one_mul (U*σ*Uᴴ),← Matrix.mul_assoc E 1,Matrix.mul_one,← Matrix.sub_mul]
  rw [← gramEq,← Matrix.mul_assoc,← Matrix.mul_assoc]
  apply (traceNorm_mul_le_frobeniusNorm _ _).trans
  rwa [frobeniusNorm_conjTranspose,norm,mul_one]

end Plateau
end BabaiDiameter.LogLog.Quantum
