import BabaiDiameter.LogLog.SegmentSquareMean

/-! A scalar bound on the second moment with a positive error of
controlled trace. Both parts are preserved under convex averaging. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I X : Type}
variable [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ} {c b c' b' : ℝ}

def Upper (A : Matrix I I ℂ) (c b : ℝ) : Prop :=
  ∃ Z : Matrix I I ℂ, 0 ≤ Z ∧ Z.trace.re ≤ b ∧ A ≤ c • (1:Matrix I I ℂ) + Z

namespace Upper

theorem lower (h : Upper B c b) (le : A ≤ B) : Upper A c b := by
  obtain ⟨Z,p,r,u⟩ := h
  exact ⟨Z,p,r,le.trans u⟩

theorem weaken (h : Upper A c b) (sc : c ≤ c') (tr : b ≤ b') : Upper A c' b' := by
  obtain ⟨Z,p,r,u⟩ := h
  exact ⟨Z,p,r.trans tr,u.trans (add_le_add (smul_le_smul_of_nonneg_right sc zero_le_one) le_rfl)⟩

theorem add (h : Upper A c b) (k : Upper B c' b') : Upper (A+B) (c+c') (b+b') := by
  obtain ⟨Z,p,r,u⟩ := h
  obtain ⟨T,q,s,w⟩ := k
  refine ⟨Z+T,add_nonneg p q,?_,?_⟩
  · rw [trace_add,Complex.add_re]
    exact add_le_add r s
  · rw [add_smul,add_add_add_comm]
    exact add_le_add u w

theorem mul (h : Upper A c b) {a : ℝ} (p : 0 ≤ a) :
    Upper (a • A) (a*c) (a*b) := by
  obtain ⟨Z,q,r,u⟩ := h
  refine ⟨a • Z,smul_nonneg p q,?_,?_⟩
  · rw [trace_smul,Complex.smul_re,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left r p
  · rw [← smul_smul,← smul_add]
    exact smul_le_smul_of_nonneg_left u p

theorem rotate (h : Upper A c b) (u : B ∈ unitaryGroup I ℂ) :
    Upper (B*A*Bᴴ) c b := by
  obtain ⟨Z,p,r,le⟩ := h
  have l : Bᴴ*B = 1 := mem_unitaryGroup_iff'.mp u
  have k : B*Bᴴ = 1 := mem_unitaryGroup_iff.mp u
  refine ⟨B*Z*Bᴴ,nonneg_iff_posSemidef.mpr
    ((nonneg_iff_posSemidef.mp p).mul_mul_conjTranspose_same B),?_,?_⟩
  · rw [trace_mul_cycle,l,Matrix.one_mul]
    exact r
  · apply (mul_mul_conjTranspose_le le B).trans_eq
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,k]

theorem average (μ : Law X) {F : X → Matrix I I ℂ}
    (h : ∀ i ∈ μ.support, Upper (F i) c b) :
    Upper (mean μ F) c b := by
  choose! Z pos tr le using h
  refine ⟨mean μ Z,mean_pos μ pos,?_,?_⟩
  · rw [mean_trace]
    exact μ.ex_le_const_support tr
  · apply (mean_mono μ le).trans_eq
    rw [mean_add,mean_const]

theorem trace (h : Upper A c b) : A.trace.re ≤ (Fintype.card I:ℝ)*c + b := by
  obtain ⟨Z,_,r,le⟩ := h
  refine (trace_mono le).trans ?_
  rw [trace_add,trace_smul,Matrix.trace_one,Complex.add_re,Complex.smul_re,smul_eq_mul,
    Complex.natCast_re,mul_comm]
  exact add_le_add le_rfl r

end Upper
end Squares
end BabaiDiameter.LogLog.Bridge
