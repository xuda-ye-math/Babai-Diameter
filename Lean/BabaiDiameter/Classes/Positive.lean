import BabaiDiameter.Classes.Center

/-! In an active representation of a simple group, nonidentity elements are nonscalar. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

def lift (ρ : UnitaryRep G I) : G →* unitaryGroup I ℂ where
  toFun g := ⟨ρ g,ρ.mem_unitaryGroup g⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' _ _ := Subtype.ext (map_mul ρ _ _)

variable [IsSimpleGroup G] (na : ¬ IsMulCommutative G) (act : Active ρ)
include act

theorem faithful : Function.Injective ρ := by
  have i := Sections.inj_or_zero (lift ρ)
  obtain ⟨g,m⟩ := act
  have inj := i.resolve_right fun p => m (congrArg Subtype.val (p g))
  exact fun _ _ e => inj (Subtype.ext e)

include na

theorem positive (n : x ≠ 1) : 0 < energy ρ x := by
  have ne : dev ρ x ≠ 0 := by
    intro e
    have t := sub_eq_zero.mp e
    have p : x ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply faithful act
      rw [map_mul,map_mul,t,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    rw [Sections.centerless na] at p
    exact n (Subgroup.mem_bot.mp p)
  exact sq_pos_of_ne_zero (mt frobeniusNorm_eq_zero.mp ne)

omit act na in
theorem minimum [Fintype G] (ρ : UnitaryRep G I) : ∃ x : G, x ≠ 1 ∧ ∀ y : G, y ≠ 1 → energy ρ x ≤ energy ρ y := by
  classical
  obtain ⟨g,t⟩ := exists_ne (1:G)
  let A := univ.filter (fun x : G => x ≠ 1)
  obtain ⟨x,p,h⟩ := exists_min_image A (energy ρ) ⟨g,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  exact ⟨x,(mem_filter.mp p).2,fun y e => h y (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

end BabaiDiameter.Classes
