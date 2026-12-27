import BabaiDiameter.Width.Refresh
import BabaiDiameter.Mixing.Duration

/-! Entrywise control on the regular representation implies full support. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

theorem Mix.entrywise (h : Mix μ a) (ρ : UnitaryRep G I) (i j : I) :
    ‖transform μ ρ i j - transform (unif G) ρ i j‖ ≤ a := by
  have k := h.coeff ρ (Pi.single i 1) (Pi.single j 1)
  rw [inner_transform,inner_transform] at k
  have e (A : Matrix I I ℂ) :
      ip (Pi.single i 1) (A *ᵥ Pi.single j 1) = A i j := by
    rw [ip,star_dotProduct,dotProduct_single_one,Pi.star_apply,star_star,mulVec_single_one]; rfl
  rw [e,e] at k
  simpa using k

theorem regular [DecidableEq G] (μ : Law G) (g : G) :
    transform μ (UnitaryRep.ofMulAction G G) g 1 = (μ.mass g:ℂ) := by
  rw [entry,HS.cx_all]
  simp [UnitaryRep.ofMulAction_apply]

theorem Mix.full (h : Mix μ a) (small : a < 1/(Fintype.card G:ℝ)) (g : G) :
    g ∈ μ.support := by
  classical
  by_contra no
  have k := h.entrywise (UnitaryRep.ofMulAction G G) g 1
  rw [regular,regular,Law.mass_eq_zero no,Complex.ofReal_zero,zero_sub,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (Law.mass_nonneg _ _),mass_unif] at k
  exact small.not_ge k

theorem Mix.run (h : Mix μ a) (n : ℕ) : Mix (Mixing.run μ n) (a^n) := by
  induction n with
  | zero =>
    rw [Mixing.run,pow_zero]
    refine ⟨fun g f => by simp [cx_pure],zero_le_one,?_⟩
    intro d ρ _ _
    refine ⟨1,?_,norm_one.le⟩
    rw [one_smul]
    ext i j
    rw [entry,cx_pure,map_one]
  | succ n ih =>
    rw [Mixing.run,pow_succ']
    exact h.product ih

end BabaiDiameter.Width
