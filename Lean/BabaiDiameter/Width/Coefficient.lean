import BabaiDiameter.Width.Mix

/-! Irreducible scalar bounds imply bounds for each matrix coefficient. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

theorem inner_transform (μ : Law G) (ρ : UnitaryRep G I) (v w : I → ℂ) :
    cx μ (fun g => ip v (ρ g *ᵥ w)) = ip v (transform μ ρ *ᵥ w) := by
  simp only [ip,dotProduct,mulVec,cx_sum,cx_left,cx_right,entry]

theorem Mix.inner (h : Mix μ a) {d : ℕ} (ρ : UnitaryRep G (Fin d))
    (irr : ρ.IsIrreducible) (v w : Fin d → ℂ) :
    ‖cx μ (fun g => ip v (ρ g *ᵥ w)) - cx (unif G) (fun g => ip v (ρ g *ᵥ w))‖ ≤
      a * ((l2Norm v ^ 2 + l2Norm w ^ 2)/2) := by
  obtain ⟨c,eq,le⟩ := h.diff ρ irr
  rw [inner_transform,inner_transform,ip,ip,← dotProduct_sub,← Matrix.sub_mulVec,eq,
    Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul,norm_mul]
  have k : ‖ip v w‖ ≤ (l2Norm v ^ 2 + l2Norm w ^ 2)/2 :=
    (ip_norm _ _).trans (by nlinarith only [sq_nonneg (l2Norm v - l2Norm w)])
  exact mul_le_mul le k (norm_nonneg _) h.nn

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {ρ : UnitaryRep G I}
  {φ : ∀ i, UnitaryRep G (Fin (d i))} {V : ∀ i, Matrix I (Fin (d i)) ℂ}

omit [Fintype G] in
theorem norms (h : ρ.IsDecomposition φ V) (v : I → ℂ) :
    ∑ i, l2Norm ((V i)ᴴ *ᵥ v)^2 = l2Norm v ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← ip_self]
  exact (h.dotProduct_eq_sum v v).symm

omit [Fintype G] in
theorem inner_sum (h : ρ.IsDecomposition φ V) (v w : I → ℂ) (g : G) :
    ip v (ρ g *ᵥ w) =
      ∑ i, ip ((V i)ᴴ *ᵥ v) (φ i g *ᵥ ((V i)ᴴ *ᵥ w)) := by
  rw [h.apply_eq,Matrix.sum_mulVec,ip,dotProduct_sum]
  apply sum_congr rfl
  intro i _
  simp only [ip,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
    mulVec_mulVec,Matrix.mul_assoc]

end BabaiDiameter.Width
