import BabaiDiameter.LogLog.WindowConstants
import BabaiDiameter.LogLog.WindowBase
import BabaiDiameter.LogLog.WindowWitness

/-! The first alphabet is contained in the original table. Small motion
of the initial vector gives both initial energy estimates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}

variable (reg : Regime k X)
include reg

theorem tail_cost {b : ℝ} (hi : b ≤ X^8) :
    exp (b-X^12/2) ≤ 1 / radiusScale k X ^ 4000 := by
  rw [radiusScale,← exp_nat_mul,Nat.cast_ofNat,one_div,← exp_neg,exp_le_exp]
  have t : 10000 ≤ X^4 := by
    linarith only [reg.large,le_self_pow₀ reg.xpos (by decide : 4 ≠ 0)]
  linarith only [hi,reg.parameter_bounds.2,mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ X^8),
    pow_le_pow_right₀ reg.xpos (by decide : 2 ≤ 8),sq_nonneg X]

theorem seed_cost :
    (3 * radiusScale k X ^ 201 * (3/radiusScale k X ^ 1900))^2 +
    4 * (1/radiusScale k X ^ 4000) ≤ 1/radiusScale k X ^ 3200 := by
  let Q := radiusScale k X
  have qp : 0 < Q := exp_pos _
  have q : 100 ≤ Q := by unfold Q; linarith [reg.scale_large]
  have q1 : 1 ≤ Q := by linarith
  change (3*Q^201*(3/Q^1900))^2 + 4*(1/Q^4000) ≤ 1/Q^3200
  rw [show (3*Q^201*(3/Q^1900))^2 = 81*(1/Q^3398) by field_simp; norm_num]
  have le : 1/Q^4000 ≤ 1/Q^3398 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q1 (by decide))
  have h : 85*(1/Q^3398) ≤ 1/Q^3200 := by
    field_simp
    exact le_trans (by linarith) (le_self_pow₀ q1 (by decide))
  linarith only [le,h]

theorem mean_cost : X^5 * walkScale k X * (3/radiusScale k X^1900)^2 ≤ cost 0 X ^ 2 := by
  have xp := reg.positive
  have q1 : 1 ≤ radiusScale k X := by linarith [reg.scale_large]
  have qp : 0 < radiusScale k X := exp_pos _
  simp only [cost,Nat.cast_zero,mul_zero,add_zero,walkScale_eq]
  field_simp
  have a := reg.dominates_fixed (m:=7) (by norm_num)
  have b := pow_le_pow_right₀ q1 (by decide : 2 ≤ 3600)
  linarith only [b,mul_le_mul_of_nonneg_right (show 3^2 ≤ radiusScale k X by
    linarith only [reg.scale_large]) (pow_nonneg xp.le 7),mul_le_mul_of_nonneg_right a qp.le]

variable (adm : Admissible A) (slow : ∀ g ∈ A, displacement v g ≤ 3/radiusScale k X ^ 1900)
include slow

theorem seed_mean :
    X^5 * walkScale k X * stepEnergy (unifOn A ⟨1,adm.unit⟩) v ≤ cost 0 X ^ 2 := by
  apply le_trans _ (mean_cost reg)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg reg.positive.le _) reg.walkScale_pos.le)
  apply Law.ex_le_const_support
  exact fun g hg => pow_le_pow_left₀ (l2Norm_nonneg _) (slow g ((support_unifOn A ⟨1,adm.unit⟩).subset hg)) _

theorem seed_energy {x : G} (unit : l2Norm v = 1) (hx : x ∈ ball A (startRadius X))
    {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ X^8) :
    energy v (referenceLaw reg adm) x b 0 ≤ 1/radiusScale k X ^ 3200 := by
  have xp := reg.positive
  have wp := reg.walkScale_pos
  have qp : 0 < radiusScale k X := exp_pos _
  apply cappedMax_le lo
  intro ν dom
  let p := fun g => g ∉ ball A (walkScale k X * X^12)
  have inside (g : G) (hg : ¬p g) :
      quadratic v x 0 g ≤ (3*radiusScale k X^201*(3/radiusScale k X^1900))^2 := by
    have len := (wordBalls A).conjugate (by positivity : 0 ≤ walkScale k X*X^12) (sq_nonneg _)
      (not_not.mp hg) (ball_mono (start_fits reg) hx)
    have inc := word_subset_disp (by positivity : 0 ≤ 3/radiusScale k X^1900)
      (by positivity : 0 ≤ 3 * radiusScale k X^201)
      (show A ⊆ dispBall v (3/radiusScale k X^1900) from fun g h => mem_dispBall.mpr (slow g h))
    rw [quadratic,add_zero]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) (mem_dispBall.mp
      (inc (ball_mono reg.short_conjugate_length len))) _
  have all (g : G) : quadratic v x 0 g ≤ 4 := by
    rw [quadratic,add_zero,show (4:ℝ)=2^2 by norm_num]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) ((displacement_trivial _ _).trans_eq
      (by rw [unit,mul_one])) _
  exact ((ex_exception ν p (sq_nonneg _) inside all).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((reference_tail reg adm dom).trans (tail_cost reg hi))
      (by norm_num)))).trans (seed_cost reg)

end BabaiDiameter.LogLog.Window
