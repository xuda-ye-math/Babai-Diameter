import BabaiDiameter.LogLog.QuantumTwiceRotation

/-! Apply the sequential bound to the real and imaginary parts. The
adjoint average supplies the test matrix for each sample separately. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open Twice

theorem twice {I Y Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y]
    (μ : Law Z) (ν : Law Y) (U : Y → Matrix I I ℂ)
    (unit : ∀ y, U y ∈ unitaryGroup I ℂ)
    (T : Z → Matrix I I ℂ)
    (st : ∀ z ∈ μ.support, (T z).opNorm ≤ 1)
    {P ξ : ℝ} (pp : 10 ≤ P) (small : 2*(Fintype.card I:ℝ) ≤ P)
    (weak : ∀ θ : Matrix I I ℂ, State θ → μ.ex (fun z => ‖(θ*T z).trace‖) ≤ ξ)
    (comm : ∀ Q : Matrix I I ℂ, Q.opNorm ≤ 1 → ∀ z ∈ μ.support,
      let A := avg ν (fun y => U y * Q * (U y)ᴴ)
      (A*T z-T z*A).opNorm ≤ 1/P^5)
    (n : ℕ) (np : 1 ≤ n) :
    μ.ex (fun z => (rotateMean ν U (T z)).frobeniusNorm^2) / (Fintype.card I:ℝ) ≤
      2*(ξ + (n:ℝ)/P + 10*Real.sqrt (Real.log (Fintype.card I) / (n:ℝ))) := by
  let term (c : ℂ) (z : Z) := (witness ν U c (T z) * part c (T z)).trace.re
  have bound (c : ℂ) (hc : ‖c‖ = 1) :
      μ.ex (term c) / (Fintype.card I:ℝ) ≤
        ξ + (n:ℝ)/P + 10*Real.sqrt (Real.log (Fintype.card I) / (n:ℝ)) := by
    have p : 1 ≤ P := by linarith only [pp]
    apply sequential μ (fun z => witness ν U c (T z)) (fun z => part c (T z))
      (fun z hz => ⟨witness_herm ν U c _,witness_op ν unit hc (st z hz)⟩)
      (fun z hz => ⟨herm c _,op hc (st z hz)⟩) p small _ _ n np
    · intro θ s
      exact (μ.ex_mono_support (fun z _ => Twice.test hc s.1.isHermitian (T z))).trans (weak _ s)
    · intro y hy
      apply μ.ex_le_const_support
      intro z hz
      apply (Twice.commutator hc (witness_herm ν U c (T z)) (T y)).trans
      apply (comm _ (op hc (rotate_op ν unit (st z hz))) y hy).trans
      exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le p) _)
        (pow_le_pow_right₀ p (by decide))
  have identity (z : Z) : (rotateMean ν U (T z)).frobeniusNorm^2 =
      term 1 z + term Complex.I z := by
    unfold term
    rw [witness_value,witness_value,square]
  simp only [identity,Law.ex_add,add_div,two_mul]
  exact add_le_add (bound 1 norm_one) (bound Complex.I Complex.norm_I)

end BabaiDiameter.LogLog.Quantum
