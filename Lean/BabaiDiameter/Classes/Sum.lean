import BabaiDiameter.Classes.Conjugate

/-! Bounding the mean energy of a commutator of two conjugacy classes. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

variable [Fintype G] [Nonempty I]

theorem upper (irr : ρ.IsIrreducible) (x y : G) :
    (∑ g : G, energy ρ ⁅x,g*y*g⁻¹⁆) ≤ 4*Fintype.card G * (energy ρ x*energy ρ y) /
      Fintype.card I := by
  apply (sum_le_sum (s:=univ) (fun g _ => comm_bound ρ x y g)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,moment irr,moment_inv irr,energy,energy]
  exact le_of_eq (by ring)

theorem upper_all (irr : ρ.IsIrreducible) (x : G) {F : Finset G}
    (family : ∀ y ∈ F, ∃ g, g*x*g⁻¹ = y) :
    (∑ g : G, ∑ y ∈ F, energy ρ ⁅x,g*y*g⁻¹⁆) ≤
      F.card * (4*Fintype.card G * energy ρ x^2 / Fintype.card I) := by
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y m
  obtain ⟨g,rfl⟩ := family _ m
  exact (upper irr x _).trans_eq (by rw [invariant,sq])

end BabaiDiameter.Classes
