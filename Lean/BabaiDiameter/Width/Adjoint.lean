import BabaiDiameter.Width.Transfer

/-! Commutator characters are diagonal coefficients of the conjugation action. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

open scoped Kronecker
variable (ρ : UnitaryRep G I)

omit [Fintype G] in
theorem action (x : G) (B : Matrix I I ℂ) :
    (ρ.tensor ρ.dual) x *ᵥ HS.vec B = HS.vec (ρ x * B * (ρ x)ᴴ) := by
  funext p
  simp only [HS.vec,mulVec,dotProduct,tensor_apply,kroneckerMap_apply,dual_apply,
    Fintype.sum_prod_type_right,Matrix.mul_apply,sum_mul,conjTranspose_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype G] in
theorem coefficient (x y : G) :
    ip (HS.vec (ρ y)) ((ρ.tensor ρ.dual) x *ᵥ HS.vec (ρ y)) = ρ.character ⁅x,y⁆ := by
  rw [action,HS.vec_ip,HS.pair,Matrix.trace_mul_comm,← apply_inv,← apply_inv,
    commutatorElement_def,character,map_mul,map_mul,map_mul]

omit [Fintype G] in
theorem unit (y : G) : l2Norm (HS.vec (ρ y)) ^ 2 = Fintype.card I := by
  apply Complex.ofReal_injective
  rw [← ip_self,HS.vec_ip,HS.pair,conjTranspose_mul_self,Matrix.trace_one,
    Complex.ofReal_natCast]

theorem Mix.first (h : Mix μ a) (y : G) :
    ‖cx μ (fun x => ρ.character ⁅x,y⁆) - cx (unif G) (fun x => ρ.character ⁅x,y⁆)‖ ≤
      a * Fintype.card I := by
  simpa only [coefficient,unit] using h.diagonal (ρ.tensor ρ.dual) (HS.vec (ρ y))

theorem Mix.second (h : Mix μ a) (x : G) :
    ‖cx μ (fun y => ρ.character ⁅x,y⁆) - cx (unif G) (fun y => ρ.character ⁅x,y⁆)‖ ≤
      a * Fintype.card I := by
  have e (y : G) : ρ.character ⁅x,y⁆ = conj (ρ.character ⁅y,x⁆) := by
    rw [← Complex.star_def,← character_inv]
    congr 1
    rw [commutatorElement_def,commutatorElement_def]
    group
  simp only [e,cx_conj,← map_sub,Complex.norm_conj]
  exact h.first ρ x

end BabaiDiameter.Width
