import BabaiDiameter.Width.Central

/-! Fourier transforms of central laws are scalar on each irreducible representation. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

noncomputable def transform (μ : Law G) (ρ : UnitaryRep G I) : Matrix I I ℂ :=
  ρ.fourier (fun g => (μ.mass g : ℂ))

variable (ρ : UnitaryRep G I)

theorem entry (μ : Law G) (i j : I) :
    transform μ ρ i j = cx μ (fun x => ρ x i j) := by
  rw [transform,fourier_apply,HS.cx_all]

theorem trace (μ : Law G) : (transform μ ρ).trace = cx μ ρ.character := by
  rw [transform,trace_fourier,HS.cx_all]

theorem transform_uniform : transform (unif G) ρ = ρ.average := by
  rw [transform,average_eq_fourier]
  simp only [mass_unif,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]

omit [Fintype J] [DecidableEq J] in
theorem left (μ : Law G) (A : Matrix J I ℂ) (i : J) (j : I) :
    (A * transform μ ρ) i j = cx μ fun x => (A * ρ x) i j := by
  simp only [Matrix.mul_apply,entry,cx_sum,cx_left]

omit [Fintype J] [DecidableEq J] in
theorem right (μ : Law G) (A : Matrix I J ℂ) (i : I) (j : J) :
    (transform μ ρ * A) i j = cx μ fun x => (ρ x * A) i j := by
  simp only [Matrix.mul_apply,entry,cx_sum,cx_right]

theorem transform_product (μ ν : Law G) :
    transform (convolve μ ν) ρ = transform μ ρ * transform ν ρ := by
  ext i j
  rw [entry,Testing.cx_convolve,right]
  exact cx_congr _ fun x => by simp only [left,map_mul]

theorem commute (p : Central μ) : transform μ ρ ∈ intertwiners ρ ρ := by
  intro g
  ext i j
  rw [left,right,← p g (fun x => (ρ x * ρ g) i j)]
  simp only [← map_mul,inv_mul_cancel_right]

theorem scalar (h : ρ.IsIrreducible) (p : Central μ) :
    transform μ ρ = (cx μ ρ.character / (Fintype.card I : ℂ)) • (1 : Matrix I I ℂ) := by
  rw [← trace]
  exact h.eq_trace_smul_one (commute ρ p)

end BabaiDiameter.Width
