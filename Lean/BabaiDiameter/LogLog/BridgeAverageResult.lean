import BabaiDiameter.LogLog.BridgeAverageSpectral

/-! An admissible state passing all tests or one finite mixture with a small exceptional trace. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical

namespace Averaging
variable {I X : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem trace_mean (μ : Law X) (B : X → Matrix I I ℂ) (ρ : Matrix I I ℂ) :
    (ρ * Quantum.mean μ B).trace.re = μ.ex (fun i => (ρ*B i).trace.re) := by
  simp only [Quantum.mean, Law.ex_eq_sum_support, Matrix.mul_sum, Matrix.mul_smul, trace_sum,
    trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]

omit [DecidableEq I] in
theorem mean_le (μ : Law X) (B : X → Matrix I I ℂ) (T : Matrix I I ℂ) (hi : ∀ i, B i ≤ T) :
    Quantum.mean μ B ≤ T := by
  calc
    _ ≤ Quantum.mean μ (fun _ => T) :=
      Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (hi i) (μ.mass_nonneg i)
    _ = T := Quantum.mean_const μ T

end Averaging

theorem alternative {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (B : X → Matrix I I ℂ) (lo : ∀ i, 0 ≤ B i)
    (hi : ∀ i, B i ≤ (4:ℝ) • (1:Matrix I I ℂ)) {θ ν : ℝ}
    (tp : 0 < θ) (vp : 0 < ν) (small : ν ≤ (Fintype.card I:ℝ)) :
    (∃ ρ : Matrix I I ℂ, Quantum.State ρ ∧ ν*ρ.opNorm ≤ 1 ∧ ∀ i, θ ≤ (ρ*B i).trace.re) ∨
    ∃ (μ : Law X) (Z : Matrix I I ℂ), 0 ≤ Z ∧ Z.trace.re ≤ 4*ν ∧
      Quantum.mean μ B ≤ (2*θ) • (1:Matrix I I ℂ) + Z := by
  by_cases yes : ∃ ρ ∈ Averaging.allowed I ν, ∀ i, θ ≤ (ρ*B i).trace.re
  · obtain ⟨ρ,⟨hρ,b⟩,h⟩ := yes
    exact Or.inl ⟨ρ,hρ,b,h⟩
  obtain ⟨μ,hμ⟩ := Averaging.reduce B (θ := θ) vp small fun ρ hρ h => yes ⟨ρ,hρ,h⟩
  have nn : 0 ≤ Quantum.mean μ B :=
    Finset.sum_nonneg fun i _ => smul_nonneg (μ.mass_nonneg i) (lo i)
  refine Or.inr ⟨μ,Averaging.exceptional (Matrix.nonneg_iff_posSemidef.mp nn).isHermitian
    (Averaging.mean_le μ B _ hi) tp vp ?_⟩
  intro ρ hρ
  rw [Averaging.trace_mean]
  exact hμ ρ hρ

end BabaiDiameter.LogLog.Bridge
