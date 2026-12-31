import BabaiDiameter.LogLog.CommonSumLaw

/-! Each gain is charged to the change in Choi entropy along the tail. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Common

theorem telescope {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z]
    {n k : ℕ} (μ : Fin n → _root_.Law Z) (A : Fin n → Z → Matrix I I ℂ)
    (X : Fin n → Fin k → Matrix I I ℂ)
    (Ω : Fin n → Matrix (Fin k × I) (Fin k × I) ℂ) {ε δ r : ℝ}
    (ep : 0 ≤ ε) (dp : 0 < δ) (ds : δ ≤ 1) (fit : 2*(n:ℝ)*ε ≤ δ)
    (unit : ∀ i z, A i z ∈ unitaryGroup I ℂ)
    (order : ∀ i j, i < j → ∀ a, ∀ z ∈ (μ j).support,
      (A j z*X i a-X i a*A j z).opNorm ≤ ε)
    (state : ∀ i, State (Ω i))
    (marg : ∀ i b c, ∑ a, Ω i (a,b) (a,c) = ((Fintype.card I:ℂ)⁻¹ • (1:Matrix I I ℂ)) b c)
    (close : ∀ i (U : Matrix I I ℂ), U ∈ unitaryGroup I ℂ → ∀ t : ℝ,
      (∀ a, (U*X i a-X i a*U).opNorm ≤ t) →
        (hat U*Ω i*(hat U)ᴴ-Ω i).traceNorm ≤ 2*t)
    (gain : ∀ i, r ≤ entropy (twirl (μ i) (A i) (Ω i)) - entropy (Ω i))
    (js : List (Fin n)) (sorted : js.Pairwise (· < ·)) (len : js.length ≤ n) :
    (js.length:ℝ)*r ≤ entropy (choi (law μ A js)) + js.length*(2*(k:ℝ)*Fintype.card I*δ*log (exp 1 / δ)) := by
  induction js with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,zero_mul,zero_mul,add_zero]
    exact (choi_bounds (unitary unit [])).1
  | cons i js ih =>
    obtain ⟨after,orderTail⟩ := List.pairwise_cons.mp sorted
    rw [List.length_cons] at len
    have le : js.length ≤ n := Nat.le_of_succ_le len
    have sum := ih orderTail le
    have supp := unitary (μ:=μ) unit js
    have stable (U : Matrix I I ℂ) (hu : U ∈ (law μ A js).support) :
        (hat U*Ω i*(hat U)ᴴ-Ω i).traceNorm ≤ δ := by
      apply (close i U (supp U hu) (js.length*ε)
        (fun a => error unit order i a js after U hu)).trans
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr le) (by norm_num)) ep).trans fit
    have step := (suffix (μ i) (unit i) supp (state i) (marg i) stable ⟨dp,ds⟩).2
    rw [Fintype.card_fin] at step
    have bound : r ≤ entropy (choi (law μ A (i::js))) - entropy (choi (law μ A js)) +
        (2*(k:ℝ)*Fintype.card I*δ*log (exp 1 / δ)) := (gain i).trans step
    rw [List.length_cons,Nat.cast_succ]
    linarith only [sum,bound]

end Common
end BabaiDiameter.LogLog.Quantum
