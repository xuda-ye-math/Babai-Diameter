import BabaiDiameter.LogLog.QuantumExtractSampling

/-! Choosing one family of tests. The two source variables have the
product law. In the chosen family repetitions are allowed. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

theorem extract_tests {I Y Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y] [Fintype Z]
    (μ : Law Z) (ν : Law Y) (U : Y → Matrix I I ℂ) (X : Z → Matrix I I ℂ)
    (B : Matrix I I ℂ) (unit : ∀ y, U y ∈ unitaryGroup I ℂ)
    (ux : ∀ z ∈ μ.support, X z ∈ unitaryGroup I ℂ) (op : B.opNorm ≤ 1)
    (k : ℕ) (pos : 1 ≤ k)
    (low : μ.ex (fun b => μ.ex (fun a =>
      (rotateMean ν U ((X b)ᴴ * X a * B)).frobeniusNorm^2)) / (Fintype.card I:ℝ) ≤ 1/k) :
    ∃ x : Fin k → Z, (∀ i, x i ∈ μ.support) ∧
      (∑ b, ∑ a, (rotateMean ν U ((X (x b))ᴴ * X (x a) * B)).frobeniusNorm^2) ≤
        2*(k:ℝ)*Fintype.card I := by
  refine Extract.sample μ (fun b a =>
    (rotateMean ν U ((X b)ᴴ * X a * B)).frobeniusNorm^2)
    (Nat.cast_pos.mpr Fintype.card_pos) ?_ pos low
  intro z hz
  rw [show (X z)ᴴ * X z = 1 from mem_unitaryGroup_iff'.mp (ux z hz),Matrix.one_mul]
  have small := (frobeniusNorm_le_opNorm_mul_sqrt_card (rotateMean ν U B)).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Twice.rotate_op ν unit op))
  exact (pow_le_pow_left₀ (frobeniusNorm_nonneg _) small 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

theorem select_tests {I Y Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y] [Fintype Z]
    (μ : Law Z) (ν : Law Y) (U : Y → Matrix I I ℂ) (X : Z → Matrix I I ℂ)
    (B : Matrix I I ℂ) (unit : ∀ y, U y ∈ unitaryGroup I ℂ)
    (ux : ∀ z ∈ μ.support, X z ∈ unitaryGroup I ℂ) (op : B.opNorm ≤ 1)
    (k : ℕ) (pos : 1 ≤ k)
    {P ξ : ℝ} (pp : 10 ≤ P) (small : 2*(Fintype.card I:ℝ) ≤ P)
    (weak : ∀ θ : Matrix I I ℂ, State θ → ∀ b ∈ μ.support,
      μ.ex (fun a => ‖(θ*((X b)ᴴ * X a * B)).trace‖) ≤ ξ)
    (comm : ∀ Q : Matrix I I ℂ, Q.opNorm ≤ 1 → ∀ b ∈ μ.support, ∀ a ∈ μ.support,
      let A := avg ν (fun y => U y * Q * (U y)ᴴ)
      let T := (X b)ᴴ * X a * B
      (A*T - T*A).opNorm ≤ 1/P^5)
    (n : ℕ) (np : 1 ≤ n)
    (ok : 2*(ξ + (n:ℝ)/P + 10*Real.sqrt (Real.log (Fintype.card I)/(n:ℝ))) ≤ 1/k) :
    ∃ x : Fin k → Z, (∀ i, x i ∈ μ.support) ∧
      (∑ b, ∑ a, (rotateMean ν U ((X (x b))ᴴ * X (x a) * B)).frobeniusNorm^2) ≤
        2*(k:ℝ)*Fintype.card I := by
  apply extract_tests μ ν U X B unit ux op k pos
  let T (z : Z × Z) := (X z.1)ᴴ * X z.2 * B
  have bound (z : Z × Z) (hz : z ∈ (μ.prod μ).support) : (T z).opNorm ≤ 1 := by
    obtain ⟨hb,ha⟩ := Law.mem_support_prod.mp hz
    exact opNorm_mul_le_one (opNorm_mul_le_one
      ((opNorm_conjTranspose _).trans_le (opNorm_le_one_of_unitary (ux _ hb)))
      (opNorm_le_one_of_unitary (ux _ ha))) op
  have test (θ : Matrix I I ℂ) (s : State θ) :
      (μ.prod μ).ex (fun z => ‖(θ * T z).trace‖) ≤ ξ := by
    rw [Law.ex_prod]
    exact μ.ex_le_const_support (weak θ s)
  have b := twice (μ.prod μ) ν U unit T bound pp small test
    (fun Q hq z hz => comm Q hq z.1 (Law.mem_support_prod.mp hz).1
      z.2 (Law.mem_support_prod.mp hz).2) n np
  rw [Law.ex_prod] at b
  exact b.trans ok

end BabaiDiameter.LogLog.Quantum
