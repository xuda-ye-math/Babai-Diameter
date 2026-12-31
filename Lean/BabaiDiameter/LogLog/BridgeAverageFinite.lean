import BabaiDiameter.LogLog.BridgeAverageStates

/-! Collapse an arbitrary family of strict tests to a single finitely supported law. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical

namespace Averaging
variable {I X : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem trace_cont (B : Matrix I I ℂ) :
    Continuous (fun ρ : Matrix I I ℂ => (ρ*B).trace.re) :=
  Complex.continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace

theorem finite [Fintype X] (B : X → Matrix I I ℂ) {θ ν : ℝ}
    (vp : 0 < ν) (le : ν ≤ (Fintype.card I:ℝ))
    (fail : ∀ ρ ∈ allowed I ν, ¬∀ i, θ ≤ (ρ*B i).trace.re) :
    ∃ μ : Law X, ∀ ρ ∈ allowed I ν, μ.ex (fun i => (ρ*B i).trace.re) < θ := by
  let pay := fun (ρ : Matrix I I ℂ) i => (ρ*B i).trace.re
  let C := pay '' allowed I ν
  have cv : Convex ℝ C := by
    rintro _ ⟨ρ,hρ,rfl⟩ _ ⟨σ,hσ,rfl⟩ a b ha hb hs
    refine ⟨_, convex vp hρ hσ ha hb hs, ?_⟩
    funext i
    simp only [pay,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.add_re,
      Complex.smul_re,Pi.add_apply,Pi.smul_apply]
  have cp : IsCompact C := (compact ν).image (continuous_pi fun i => trace_cont (B i))
  obtain ⟨μ,hμ⟩ := separate ((nonempty vp le).image pay) cv cp (θ := θ)
    (by rintro _ ⟨ρ,hρ,rfl⟩; exact fail ρ hρ)
  exact ⟨μ, fun ρ hρ => hμ _ ⟨ρ,hρ,rfl⟩⟩

theorem reduce (B : X → Matrix I I ℂ) {θ ν : ℝ}
    (vp : 0 < ν) (le : ν ≤ (Fintype.card I:ℝ))
    (fail : ∀ ρ ∈ allowed I ν, ¬∀ i, θ ≤ (ρ*B i).trace.re) :
    ∃ μ : Law X, ∀ ρ ∈ allowed I ν, μ.ex (fun i => (ρ*B i).trace.re) < θ := by
  let U := fun i => {ρ : Matrix I I ℂ | (ρ*B i).trace.re < θ}
  have op (i) : IsOpen (U i) := isOpen_lt (trace_cont (B i)) continuous_const
  have covers : allowed I ν ⊆ ⋃ i, U i := by
    intro ρ hρ
    obtain ⟨i,hi⟩ := not_forall.mp (fail ρ hρ)
    exact Set.mem_iUnion.mpr ⟨i,lt_of_not_ge hi⟩
  obtain ⟨t,cover⟩ := (compact ν).elim_finite_subcover U op covers
  obtain ⟨μ,hμ⟩ := finite (fun i : ↥t => B i) (θ := θ) vp le (by
    intro ρ hρ h
    obtain ⟨i,hit,short⟩ := Set.mem_iUnion₂.mp (cover hρ)
    exact (h ⟨i,hit⟩).not_gt short)
  refine ⟨μ.map Subtype.val,fun ρ hρ => ?_⟩
  rw [Law.ex_map]
  exact hμ ρ hρ

end Averaging

end BabaiDiameter.LogLog.Bridge
