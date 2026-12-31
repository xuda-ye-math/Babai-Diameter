import BabaiDiameter.LogLog.DifferenceCutColumns

/-! A uniform estimate for the expected modulus of a matrix coefficient
against a state, with an arbitrary fixed unitary on the left. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder

theorem difference_estimate {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {P : ℝ} (large : 10^10 ≤ P) (dim : (Fintype.card I:ℝ) ≤ P)
    {r : ℕ} (lo : 10 ≤ r) (hi : (r:ℝ) ≤ P)
    (S : Finset Z) (U : Z → Matrix I I ℂ) (unit : ∀ z ∈ S, U z ∈ unitaryGroup I ℂ)
    (B : Matrix I I ℂ) (star : B.IsHermitian) (op : B.opNorm ≤ 1)
    (root : ∀ E : Matrix I I ℂ, IsStarProjection E → E.rank ≤ 2*r →
      (∀ z ∈ S, (E*U z-U z*E).opNorm ≤ 1/P^2) → (B*E).opNorm ≤ 1/(r:ℝ))
    {Y : Type} [Fintype Y] (μ : Law Y) (X : Y → Matrix I I ℂ)
    (ux : ∀ y ∈ μ.support, X y ∈ unitaryGroup I ℂ)
    (near : ∀ Q : Matrix I I ℂ, State Q → ∀ z ∈ S,
      let A := avg μ (fun a => (X a)ᴴ * Q * X a)
      (A*U z-U z*A).opNorm ≤ 1/P^9)
    (θ : Matrix I I ℂ) (st : State θ) (V : Matrix I I ℂ) (uv : V ∈ unitaryGroup I ℂ) :
    μ.ex (fun a => ‖(θ*(Vᴴ * X a * B)).trace‖) ≤ 2 / Real.sqrt (r:ℝ) := by
  have bound (Q : Matrix I I ℂ) (hq : State Q) :
      (B*avg μ (fun a => (X a)ᴴ*Q*X a)*B).opNorm ≤ 4/(r:ℝ) :=
    difference_cut large dim lo hi S U unit B star op root _
      (Difference.rotated μ X ux hq) (near Q hq)
  have d := st.1.isHermitian.isDiagonalization
  exact Difference.trace_average μ (fun a => Vᴴ * X a * B) st d
    (Difference.column μ X star uv d.1 bound)

end BabaiDiameter.LogLog.Quantum
