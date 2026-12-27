import BabaiDiameter.Classes.Sum
import BabaiDiameter.Classes.Generate

/-! An explicit character-ratio gap for every nonidentity element of a nonabelian simple group. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

variable [Fintype G] [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
include na

theorem lower_all (ρ : UnitaryRep G I) (n : x ≠ 1)
    (least : ∀ y : G, y ≠ 1 → energy ρ x ≤ energy ρ y) {F : Finset G}
    (gen : Subgroup.closure (F : Set G) = ⊤) :
    Fintype.card G * energy ρ x ≤ ∑ g : G, ∑ y ∈ F, energy ρ ⁅x,g*y*g⁻¹⁆ := by
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro g _
  obtain ⟨y,t,v⟩ := noncommuting na n gen g
  apply (least _ v).trans
  exact single_le_sum (f:=fun z => energy ρ ⁅x,g*z*g⁻¹⁆) (fun _ _ => sq_nonneg _) t

variable (size : log (Nat.card G) ≤ X) (irr : ρ.IsIrreducible) (act : Active ρ)
include size irr act

theorem floor (m : y ≠ 1) : (Fintype.card I:ℝ) ≤ 8*X*energy ρ y := by
  have := irr.nonempty
  obtain ⟨x,n,l⟩ := minimum ρ
  obtain ⟨F,c,g,t⟩ := generating size n
  have e := (lower_all na ρ n l g).trans (upper_all irr x t)
  have p := positive na act n
  have a := (Layers.card_log G).trans size
  have b := e.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at b
  apply le_of_mul_le_mul_left _ (show 0 < Fintype.card G * energy ρ x by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left (l _ m)
    (show 0 ≤ X*Fintype.card G*energy ρ x by positivity)]

theorem gap (m : y ≠ 1) (big : 1 ≤ X) : ‖ratio ρ y‖ ≤ 1 - 1/(16*X) := by
  have := irr.nonempty
  have xp := zero_lt_one.trans_le big
  have p := floor na size irr act m
  have t := identity ρ y
  have d := (Nat.cast_pos.mpr (Fintype.card_pos (α:=I)) : (0:ℝ) < Fintype.card I)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ d
  linarith only [p,congrArg (fun v : ℝ => X*v) t,
    mul_nonneg (mul_nonneg xp.le d.le) (sq_nonneg (‖ratio ρ y‖-1))]

end BabaiDiameter.Classes
