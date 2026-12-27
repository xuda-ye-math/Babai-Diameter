import BabaiDiameter.Width.Fourier

/-! No nontrivial one-dimensional representations of a perfect group. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

variable (ρ : UnitaryRep G I)

def Active : Prop := ∃ g, ρ g ≠ 1

omit [Fintype G] in
theorem degree [Group.IsPerfect G] (active : Active ρ) : 2 ≤ Fintype.card I := by
  by_contra! small
  have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have comm (g h : G) : ρ g * ρ h = ρ h * ρ g := by
    ext i j
    apply sum_congr rfl
    intro k _
    rw [Subsingleton.elim j i,Subsingleton.elim k i,mul_comm]
  let N : Subgroup G :=
    { carrier := {g | ρ g = 1}
      one_mem' := map_one ρ
      mul_mem' := by intro x y hx hy; change ρ (x*y) = 1; rw [map_mul,hx,hy,one_mul]
      inv_mem' := by intro x hx; change ρ x⁻¹ = 1; rw [ρ.apply_inv,hx,conjTranspose_one] }
  have le : commutator G ≤ N := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change ρ ⁅x,y⁆ = 1
    rw [commutatorElement_def,map_mul,map_mul,map_mul,comm x y,
      Matrix.mul_assoc (ρ y) (ρ x),← map_mul,mul_inv_cancel,map_one,Matrix.mul_one,
      ← map_mul,mul_inv_cancel,map_one]
  obtain ⟨g,hg⟩ := active
  exact hg (le Group.IsPerfect.mem_commutator)

theorem no_mean (irr : ρ.IsIrreducible) (active : Active ρ) :
    transform (unif G) ρ = 0 := by
  rw [transform_uniform]
  have h : ρ.average ∈ intertwiners ρ ρ := by intro g; simp
  obtain ⟨t,eq⟩ := irr.exists_eq_smul_one h
  by_cases z : t = 0
  · rw [eq,z,zero_smul]
  obtain ⟨g,hg⟩ := active
  have k := ρ.apply_mul_average g
  rw [eq,Matrix.mul_smul,Matrix.mul_one] at k
  exact (hg (smul_right_injective _ z k)).elim

theorem inactive (neg : ¬ Active ρ) (μ : Law G) : transform μ ρ = 1 := by
  ext i j
  rw [entry]
  simp only [show ∀ g, ρ g = 1 from not_exists_not.mp neg,cx_const]

end BabaiDiameter.Width
