import BabaiDiameter.LogLog.Segment
import BabaiDiameter.LogLog.SegmentWeak
import BabaiDiameter.LogLog.BridgeAverageResult

/-! Apply the matrix alternative to the squared displacement tests. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Pale

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable {I X : Type} [Fintype I] [DecidableEq I] {A ρ : Matrix I I ℂ}

theorem test_bound (u : A ∈ unitaryGroup I ℂ) :
    (A-1)*(A-1)ᴴ ≤ (4:ℝ) • (1:Matrix I I ℂ) := by
  have r : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp u
  have eq : (4:ℝ) • (1:Matrix I I ℂ) - (A-1)*(A-1)ᴴ = (A+1)*(A+1)ᴴ := by
    rw [conjTranspose_sub,conjTranspose_add,conjTranspose_one,Matrix.sub_mul,Matrix.add_mul,
      Matrix.one_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,r,
      show (4:ℝ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
    abel
  rw [Matrix.le_iff,eq]
  exact posSemidef_self_mul_conjTranspose _

theorem test_value (u : A ∈ unitaryGroup I ℂ) (st : Quantum.State ρ) :
    ((A-1)*CFC.sqrt ρ).frobeniusNorm^2 = (ρ*((A-1)*(A-1)ᴴ)).trace.re := by
  change ((A-1)*ρ.sqrt).frobeniusNorm^2 = _
  rw [frobeniusNorm_sq_eq_re_trace,conjTranspose_mul,conjTranspose_sqrt,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,← Matrix.mul_assoc,
    st.1.sqrt_mul_self,Matrix.mul_assoc,Weak.normal u,RCLike.re_to_complex,Matrix.mul_assoc]

theorem tests [Nonempty I] (U : X → Matrix I I ℂ) (unit : ∀ i, U i ∈ unitaryGroup I ℂ)
    {L v : ℝ} (lp : 0 < L) (vp : 0 < v) (small : v ≤ Fintype.card I) :
    (∃ ρ : Matrix I I ℂ, Quantum.State ρ ∧ v*ρ.opNorm ≤ 1 ∧ ∀ i,
      2/L^2 ≤ ((U i-1)*CFC.sqrt ρ).frobeniusNorm) ∨
    ∃ (μ : Law X) (Z : Matrix I I ℂ), 0 ≤ Z ∧ Z.trace.re ≤ 4*v ∧
      Quantum.mean μ (fun i => (U i-1)*(U i-1)ᴴ) ≤ (8/L^4) • (1:Matrix I I ℂ)+Z := by
  obtain ⟨ρ,st,op,low⟩|⟨μ,Z,p,t,h⟩ :=
    Bridge.alternative (fun i => (U i-1)*(U i-1)ᴴ)
      (fun _ => (posSemidef_self_mul_conjTranspose _).nonneg)
      (fun i => test_bound (unit i)) (θ := 4/L^4) (by positivity) vp small
  · refine Or.inl ⟨ρ,st,op,fun i => ?_⟩
    have l := low i
    rw [← test_value (unit i) st,show 4/L^4 = (2/L^2)^2 by ring] at l
    exact le_of_sq_le_sq l (frobeniusNorm_nonneg _)
  exact Or.inr ⟨μ,Z,p,t,by rw [← show 2*(4/L^4) = 8/L^4 by ring]; exact h⟩

end Pale
end BabaiDiameter.LogLog.Bridge.Segment
