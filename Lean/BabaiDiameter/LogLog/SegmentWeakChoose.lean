import BabaiDiameter.LogLog.SegmentWeakMoment

/-! Choose a nontrivial commutator with small displacement. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Weak

variable {G I J X : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {A B Z : Matrix I I ℂ} {m L : ℝ}

def bracket (A B : Matrix I I ℂ) := A*B*Aᴴ*Bᴴ

theorem bracket_energy (ua : A ∈ unitaryGroup I ℂ) (ub : B ∈ unitaryGroup I ℂ) :
    (bracket A B-1).frobeniusNorm^2 ≤
      2*(((A-1)*(B-1)).frobeniusNorm^2+((B-1)*(A-1)).frobeniusNorm^2) := by
  have la : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp ua
  have lb : Bᴴ*B = 1 := mem_unitaryGroup_iff'.mp ub
  have ra : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp ua
  have rb : B*Bᴴ = 1 := mem_unitaryGroup_iff.mp ub
  have eq : (bracket A B-1)*B*A = (A-1)*(B-1)-(B-1)*(A-1) := by
    rw [bracket,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc _ Bᴴ B,lb,Matrix.mul_one,
      Matrix.sub_mul,Matrix.mul_assoc _ Aᴴ A,la,Matrix.mul_one,
      Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_sub,
      Matrix.mul_one,Matrix.mul_one]
    abel
  rw [← frobeniusNorm_mul_coisometry (bracket A B-1) rb,← frobeniusNorm_mul_coisometry _ ra,eq]
  refine (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (((A-1)*(B-1)).frobeniusNorm-((B-1)*(A-1)).frobeniusNorm)]

theorem average (μ : Law X) (A : X → Matrix I I ℂ) (unit : ∀ i, A i ∈ unitaryGroup I ℂ)
    (ub : B ∈ unitaryGroup I ℂ) {s : ℝ} (ps : 0 ≤ Z)
    (le : mean μ (fun i => (A i-1) * (A i-1)ᴴ) ≤ s • (1:Matrix I I ℂ)+Z) :
    μ.ex (fun i => (bracket (A i) B-1).frobeniusNorm^2) ≤
      4*s*(B-1).frobeniusNorm^2 + 16*Z.trace.re := by
  refine (μ.ex_mono (fun i => bracket_energy (unit i) ub)).trans ?_
  rw [Law.ex_const_mul,Law.ex_add]
  have f := average_right μ A unit ps (op_sub_one ub) le
  have g := average_left μ (fun i => A i-1) ps (op_sub_one ub) le
  linarith only [f,g]

theorem restrict (μ : Law X) (E : X → Prop) (f : X → ℝ)
    (nn : ∀ i, 0 ≤ f i) (mp : 1 ≤ m) (mass : 1/m ≤ μ.pr E) :
    ∃ i, E i ∧ f i ≤ m * μ.ex f := by
  have p := zero_lt_one.trans_le mp
  have h := (one_div_pos.mpr p).trans_le mass
  obtain ⟨i,hi,le⟩ := (μ.cond E).exists_mem_le_ex f
  refine ⟨i,((Law.mem_support_cond h).mp hi).2,le.trans ?_⟩
  have b : μ.pr E * (μ.cond E).ex f ≤ μ.ex f := by
    rw [Law.pr_mul_ex_cond]
    apply μ.ex_mono
    intro j
    split
    · exact le_rfl
    exact nn j
  rw [mul_comm m,← div_le_iff₀ p,div_eq_inv_mul,← one_div]
  exact (mul_le_mul_of_nonneg_right mass ((μ.cond E).ex_nonneg f nn)).trans b

theorem choose_step (μ : Law X) (A : X → Matrix I I ℂ)
    (unit : ∀ i, A i ∈ unitaryGroup I ℂ) (ub : B ∈ unitaryGroup I ℂ)
    (ps : 0 ≤ Z) (le : mean μ (fun i => (A i-1)*(A i-1)ᴴ) ≤ (8/L^4) • (1:Matrix I I ℂ)+Z)
    (E : X → Prop) (mp : 1 ≤ m) (mass : 1/m ≤ μ.pr E) :
    ∃ i, E i ∧ (bracket (A i) B-1).frobeniusNorm^2 ≤
      32*m/L^4*(B-1).frobeniusNorm^2 + 16*m*Z.trace.re := by
  obtain ⟨i,hi,h⟩ := restrict μ E (fun i => (bracket (A i) B-1).frobeniusNorm^2)
    (fun _ => sq_nonneg _) mp mass
  refine ⟨i,hi,h.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (average μ A unit ub ps le) (zero_le_one.trans mp)).trans_eq
    (by ring)

end Weak
end BabaiDiameter.LogLog.Bridge
