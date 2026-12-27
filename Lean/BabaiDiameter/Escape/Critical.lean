import BabaiDiameter.Escape.Simultaneous
import BabaiDiameter.Motion.Critical

/-! Apply escape to a small faithful action on an arbitrary field. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Motion Escape Real
variable {G K I : Type*} [Group G] [Fintype G] [Field K] [Fintype I] [DecidableEq I]
  [Nonempty I] {k X : ℝ} {n d : ℕ} {v : G → ℝ} {S : Finset G}

theorem Critical.simultaneous (h : Critical k X S v)
    (ρ : G →* Matrix I I K) (faithful : Function.Injective ρ)
    (small : (Fintype.card I:ℝ) ≤ X^4)
    (hit : Frequent G) (kn : 13*((n:ℝ)+4) ≤ k) :
    Simultaneous (displacementBalls v) n (radiusScale k X^33) := by
  have gen : Subgroup.closure ((displacementBalls v).sets 1 : Set G) = ⊤ := by
    change Subgroup.closure (dispBall v 1 : Set G) = ⊤
    rw [← h.first]
    exact h.optimal.1.generates
  apply (Escape.simultaneous ρ faithful zero_le_one gen hit n).mono
  rw [mul_one,← pow_mul]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) small (2*n)).trans
  rw [← pow_mul]
  refine (h.regime.dominates ?_).trans (le_self_pow₀ h.radius_exceeds.le (by decide))
  push_cast
  linarith only [kn,Nat.cast_nonneg (α:=ℝ) n]

set_option maxRecDepth 4096 in
theorem Critical.matrix_movement [IsSimpleGroup G] (h : Critical k X S v)
    (ρ : G →* Matrix I I K) (faithful : Function.Injective ρ)
    (small : (Fintype.card I:ℝ) ≤ X^4) (hit : Frequent G) (huge : 10^460 ≤ k)
    {M : G → Matrix (Fin d) (Fin d) ℂ}
    (short : ModelAt v k X (radiusScale k X^40) M)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X) :
    FirstMovement M v k X := by
  have big : 13*(((10:ℕ)^104:ℕ)+4:ℝ) ≤ k := by
    apply le_trans _ huge
    rw [show (460:ℕ) = 230 + 230 by rfl,pow_add]
    norm_num
  exact h.first_movement huge (by norm_num : (10:ℝ)^104 ≤ ((10:ℕ)^104:ℕ)) big
    short dim (h.simultaneous ρ faithful small hit big)

end BabaiDiameter
