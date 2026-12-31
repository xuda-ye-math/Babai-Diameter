import BabaiDiameter.LogLog.QuantumCommonSquares

/-! The same conjugation law works for every pair. A small entropy
increment would supply an observable violating the two squared-norm bounds. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

theorem common_gain {I Y Z : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype Y] [Fintype Z] {k : ℕ} [NeZero k]
    (ν : Law Y) (ζ : Law Z) (U : Y → Matrix I I ℂ) (A : Z → Matrix I I ℂ)
    (X : Fin k → Matrix I I ℂ) (B : Matrix I I ℂ)
    (uy : ∀ y, U y ∈ unitaryGroup I ℂ) (ua : ∀ z, A z ∈ unitaryGroup I ℂ)
    (ux : ∀ a, X a ∈ unitaryGroup I ℂ) (pos : 0 ≤ B) (op : B.opNorm ≤ 1)
    {C u : ℝ} (one : 1 ≤ C) (mass : (Fintype.card I:ℝ)/C ≤ B.trace.re)
    (low : (∑ b, ∑ a, (rotateMean ν U ((X b)ᴴ * X a * B)).frobeniusNorm^2) ≤
      2*(k:ℝ)*Fintype.card I)
    (comm : ∀ Q : Matrix (Fin k × I) (Fin k × I) ℂ, 0 ≤ Q → Q ≤ 1 →
      (∀ a, (twirl ζ A Q * hat (X a) - hat (X a) * twirl ζ A Q).opNorm ≤ u) ∧
      (∀ y ∈ ν.support, (twirl ζ A Q * hat (U y) - hat (U y) * twirl ζ A Q).opNorm ≤ u))
    (kp : 2 ≤ k) (up : 0 ≤ u) (ku : k*C*u ≤ 1/100) (big : 100*C ≤ Real.sqrt (Real.sqrt k)) :
    1/(10*C)*Real.log k <
      entropy (twirl ζ (fun z => (A z)ᴴ) (commonOmega X)) - Real.log (Fintype.card I) := by
  have c : 0 < C := zero_lt_one.trans_le one
  have hη : 0 ≤ 1/(10*C) := by positivity
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast kp
  have kl : (2:ℝ) ≤ Fintype.card (Fin k) := by rwa [Fintype.card_fin]
  apply lt_of_not_ge
  intro small
  obtain ⟨Q,p,q,t,m⟩ := twirl_cut ζ ua kl (common_state ux) (common_le ux) hη
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at t
  obtain ⟨cx,cy⟩ := comm Q p q
  obtain ⟨pp,ub⟩ := twirl_effect ζ ua p q
  have l := Common.average ux pos op mass ub m cx ν uy cy
  have h := Common.square_test pp ub t _ low
  exact Common.impossible k2 (Nat.cast_pos.mpr Fintype.card_pos) one up ku big
    (l.trans (add_le_add_left h _))

end BabaiDiameter.LogLog.Quantum
