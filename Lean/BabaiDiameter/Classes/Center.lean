import BabaiDiameter.Width.Perfect
import BabaiDiameter.Sections.Simple
import BabaiDiameter.Motion.Bracket

/-! Subtracting the scalar component of an irreducible matrix. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

noncomputable def ratio (ρ : UnitaryRep G I) (x : G) := ρ.character x / (Fintype.card I : ℂ)
noncomputable def dev (ρ : UnitaryRep G I) (x : G) := ρ x - ratio ρ x • (1 : Matrix I I ℂ)
noncomputable def energy (ρ : UnitaryRep G I) (x : G) : ℝ := (dev ρ x).frobeniusNorm^2

theorem trace_zero (ρ : UnitaryRep G I) [Nonempty I] (x : G) : (dev ρ x).trace = 0 := by
  rw [dev,trace_sub,trace_smul,trace_one,smul_eq_mul,ratio,character,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),sub_self]

theorem decompose (ρ : UnitaryRep G I) [Nonempty I] (x : G) (c : ℂ) :
    (ρ x - c • (1 : Matrix I I ℂ)).frobeniusNorm^2 =
      energy ρ x + ‖ratio ρ x - c‖^2*Fintype.card I := by
  have e : ρ x - c • (1 : Matrix I I ℂ) = dev ρ x + (ratio ρ x-c) • (1 : Matrix I I ℂ) := by
    rw [dev,sub_smul]
    abel
  rw [e,frobeniusNorm_add_sq,Matrix.mul_smul,Matrix.mul_one,trace_smul,
    trace_conjTranspose,trace_zero,star_zero,smul_zero,map_zero,mul_zero,add_zero,
    frobeniusNorm_smul,mul_pow,frobeniusNorm_one,Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

theorem lower (ρ : UnitaryRep G I) [Nonempty I] (x : G) :
    energy ρ x ≤ (ρ x - 1).frobeniusNorm^2 := by
  have e := decompose ρ x 1
  rw [one_smul] at e
  exact e.ge.trans' (le_add_of_nonneg_right (by positivity))

theorem identity (ρ : UnitaryRep G I) [Nonempty I] (x : G) :
    energy ρ x + ‖ratio ρ x‖^2*Fintype.card I = Fintype.card I := by
  have e := decompose ρ x 0
  rw [zero_smul,sub_zero,sub_zero,frobeniusNorm_sq_eq_re_trace,ρ.conjTranspose_mul_self,
    trace_one] at e
  simpa using e.symm

theorem invariant (ρ : UnitaryRep G I) [Nonempty I] (x g : G) :
    energy ρ (g*x*g⁻¹) = energy ρ x := by
  have e := identity ρ (g*x*g⁻¹)
  unfold ratio at e
  rw [ρ.character_conj] at e
  exact add_right_cancel (e.trans (identity ρ x).symm)

end BabaiDiameter.Classes
