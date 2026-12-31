import BabaiDiameter.LogLog.Approx

/-! A half trace deficit implies operator separation from all unit scalars. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Matrix Real

namespace Amplification

theorem scalar_gap {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (unit : A ∈ unitaryGroup I ℂ) (gap : ‖A.trace‖ ≤ (1 - 1 / 2) * Fintype.card I)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (Fintype.card I : ℝ) ≤ (A - z • (1 : Matrix I I ℂ)).frobeniusNorm ^ 2 := by
  have re := RCLike.re_le_norm (Aᴴ * z • (1 : Matrix I I ℂ)).trace
  have tr : ‖(Aᴴ * z • (1 : Matrix I I ℂ)).trace‖ = ‖A.trace‖ := by
    rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, trace_conjTranspose,
      norm_mul, hz, one_mul, norm_star]
  rw [tr] at re
  rw [frobeniusNorm_sub_sq, frobeniusNorm_smul, hz, one_mul, frobeniusNorm_one,
    sq_sqrt (Nat.cast_nonneg _), frobeniusNorm_sq_eq_re_trace, show Aᴴ * A = 1 from unit.1,
    trace_one, RCLike.natCast_re]
  linarith only [gap, re]

theorem op_gap {I : Type} [Fintype I] [Nonempty I] {A : Matrix I I ℂ}
    (gap : (Fintype.card I : ℝ) ≤ A.frobeniusNorm ^ 2) : 1 ≤ A.opNorm := by
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have le := gap.trans (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_le_opNorm_mul_sqrt_card _) 2)
  rw [mul_pow, sq_sqrt pos.le] at le
  exact le_of_sq_le_sq (by rw [one_pow]; exact le_of_mul_le_mul_right (by rw [one_mul]; exact le) pos)
    (opNorm_nonneg _)

end Amplification

theorem gap_half {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    {Ω : Finset G} {ε : ℝ} {M : G → Matrix I I ℂ} (localM : LocalModel Ω ε M)
    (gap : Gap Ω (1 / 2) M) :
    Separated Ω 1 M ∧ ∀ g ∈ Ω, g ≠ 1 → (Fintype.card I : ℝ) ≤ (M g - 1).frobeniusNorm ^ 2 := by
  have h (g : G) (hg : g ∈ Ω) (ne : g ≠ 1) :=
    Amplification.scalar_gap (localM.unitary g hg) (gap g hg ne)
  refine ⟨fun g hg ne z hz => Amplification.op_gap (h g hg ne z hz), ?_⟩
  intro g hg ne
  simpa only [one_smul] using h g hg ne 1 norm_one

end BabaiDiameter.LogLog
