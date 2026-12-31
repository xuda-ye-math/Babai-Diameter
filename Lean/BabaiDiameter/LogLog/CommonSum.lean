import BabaiDiameter.LogLog.CommonSumTelescope

/-! Entropy budget for an ordered family with a common label space. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical

theorem common_sum {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z]
    {n k : ℕ} [NeZero k] (μ : Fin n → _root_.Law Z) (A : Fin n → Z → Matrix I I ℂ)
    (X : Fin n → Fin k → Matrix I I ℂ)
    (Ω : Fin n → Matrix (Fin k × I) (Fin k × I) ℂ) {ε δ r : ℝ}
    (ep : 0 ≤ ε) (dp : 0 < δ) (ds : δ ≤ 1) (fit : 2*(n:ℝ)*ε ≤ δ)
    (unit : ∀ i z, A i z ∈ unitaryGroup I ℂ) (ux : ∀ i a, X i a ∈ unitaryGroup I ℂ)
    (order : ∀ i j, i < j → ∀ a, ∀ z ∈ (μ j).support,
      (A j z*X i a-X i a*A j z).opNorm ≤ ε)
    (state : ∀ i, State (Ω i))
    (marg : ∀ i b c, ∑ a, Ω i (a,b) (a,c) = ((Fintype.card I:ℂ)⁻¹ • (1:Matrix I I ℂ)) b c)
    (close : ∀ i (U : Matrix I I ℂ), U ∈ unitaryGroup I ℂ → ∀ t : ℝ,
      (∀ a, (U*X i a-X i a*U).opNorm ≤ t) →
        (hat U*Ω i*(hat U)ᴴ-Ω i).traceNorm ≤ 2*t)
    (gain : ∀ i, r ≤ entropy (twirl (μ i) (A i) (Ω i)) - entropy (Ω i)) :
    (n:ℝ)*r ≤ 2*log (Fintype.card I) + n*(2*(k:ℝ)*Fintype.card I*δ*log (exp 1 / δ)) := by
  -- The supplied stability estimate already incorporates unitarity of the labels.
  have _ := ux
  let js := List.ofFn (fun i : Fin n => i)
  have len : js.length = n := List.length_ofFn
  have sorted : js.Pairwise (· < ·) := List.pairwise_ofFn.mpr fun _ _ h => h
  have bound := Common.telescope μ A X Ω ep dp ds fit unit order state marg close gain js sorted len.le
  rw [len] at bound
  exact bound.trans (add_le_add (choi_bounds (Common.unitary unit js)).2 le_rfl)

end BabaiDiameter.LogLog.Quantum
