import BabaiDiameter.Width.Adjoint

/-! The expected irreducible character of a uniform commutator is the reciprocal degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

variable (ρ : UnitaryRep G I) (irr : ρ.IsIrreducible)
include irr

theorem inner_uniform (y : G) :
    cx (unif G) (fun x => ρ.character ⁅x,y⁆) =
      ρ.character y * star (ρ.character y) / (Fintype.card I:ℂ) := by
  rw [uniform]
  have e (x : G) : ρ.character ⁅x,y⁆ = (ρ x * ρ y * (ρ x)ᴴ * (ρ y)ᴴ).trace := by
    rw [commutatorElement_def,character,map_mul,map_mul,map_mul,apply_inv,apply_inv]
  simp only [e,← Matrix.trace_sum,← Matrix.sum_mul,irr.sum_conj]
  rw [Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_conjTranspose,
      smul_eq_mul,character]
  have nz : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem full_uniform :
    cx (bracket (unif G) (unif G)) ρ.character = (Fintype.card I:ℂ)⁻¹ := by
  rw [cx_bracket,cx_comm]
  simp only [inner_uniform ρ irr]
  rw [uniform,← sum_div,sum_character_mul_star,irr.multiplicity_self]
  have nz : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Nat.cast_one,mul_one]
  field_simp

omit irr in
theorem Mix.bracket_error (h : Mix μ a) :
    ‖cx (bracket μ μ) ρ.character -
      cx (bracket (unif G) (unif G)) ρ.character‖ ≤ 2*a*Fintype.card I := by
  let f := fun (x y : G) => ρ.character ⁅x,y⁆
  rw [cx_bracket,cx_bracket,two_mul,add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cx μ (fun x => cx (unif G) (f x))) _).trans
  refine add_le_add (cx_delta _ fun x _ => h.second ρ x) ?_
  rw [cx_comm μ (unif G),cx_comm (unif G) (unif G)]
  exact cx_delta _ fun y _ => h.first ρ y

end BabaiDiameter.Width
