import BabaiDiameter.LogLog.QuantumCommonComm

/-! Average all blocks with one conjugating law, retaining the common
observable and the common weight in the whole sum. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Common

variable {I : Type} [Fintype I] {k : ℕ}
  {Q : Matrix (Fin k × I) (Fin k × I) ℂ} {X : Fin k → Matrix I I ℂ}
  {B U : Matrix I I ℂ} {C η u : ℝ}
  [DecidableEq I] [Nonempty I] [NeZero k]
  (ux : ∀ a, X a ∈ unitaryGroup I ℂ)
  (pos : 0 ≤ B) (op : B.opNorm ≤ 1) (mass : (Fintype.card I:ℝ)/C ≤ B.trace.re)
  (ub : Q ≤ 1) (test : 1-2*η ≤ (Q * commonOmega X).trace.re)
  (cx : ∀ a, (Q * hat (X a) - hat (X a) * Q).opNorm ≤ u)

include ux pos op mass ub test cx

theorem point (hu : U ∈ unitaryGroup I ℂ)
    (cy : (Q * hat U - hat U * Q).opNorm ≤ u) :
    (k:ℝ) * ((Fintype.card I:ℝ)*(1/C - 2*η - u)) ≤
      (∑ b, ∑ a, (block Q b a * (Uᴴ * ((X b)ᴴ * X a * B) * U)).trace.re) +
        k * (k * (3*u*Fintype.card I)) := by
  have le : B ≤ 1 := by
    simpa only [one_smul] using
      ((nonneg_iff_posSemidef.mp pos).opNorm_le_iff_le_smul_one zero_le_one).mp op
  have l := lower ux hu le mass ub test cy
  have pk := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos k)
  rw [expansion,le_inv_mul_iff₀ pk] at l
  apply l.trans
  apply (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => term ux hu cx cy op b a).trans_eq
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem average {Y : Type} [Fintype Y] (ν : Law Y) {U : Y → Matrix I I ℂ}
    (uy : ∀ y, U y ∈ unitaryGroup I ℂ)
    (cy : ∀ y ∈ ν.support, (Q * hat (U y) - hat (U y) * Q).opNorm ≤ u) :
    (k:ℝ) * ((Fintype.card I:ℝ)*(1/C - 2*η - u)) ≤
      (∑ b, ∑ a, (block Q b a * rotateMean ν U ((X b)ᴴ * X a * B)).trace.re) +
        k * (k * (3*u*Fintype.card I)) := by
  have l := ν.const_le_ex_support fun y hy => point ux pos op mass ub test cx (uy y) (cy y hy)
  rw [Law.ex_add,Law.ex_const] at l
  apply l.trans_eq
  congr 1
  simp only [Law.ex_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [trace_mul_comm,rotateMean,avg_trace_mul]
  exact ν.ex_congr_support fun y _ => congrArg Complex.re (trace_mul_comm _ _)

end Common
end BabaiDiameter.LogLog.Quantum
