import BabaiDiameter.Second.Expand
import Shared.Algebra.Representations.Plancherel
import Mathlib.GroupTheory.IsPerfect

/-! Central laws are closed under convolution and independent commutators. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}

def Central (μ : Law G) : Prop :=
  ∀ g : G, ∀ f : G → ℂ, cx μ (fun x => f (g*x*g⁻¹)) = cx μ f

noncomputable def bracket (μ ν : Law G) : Law G :=
  μ.bind fun x => ν.map fun y => ⁅x,y⁆

theorem cx_bracket (μ ν : Law G) (f : G → ℂ) :
    cx (bracket μ ν) f = cx μ (fun x => cx ν (fun y => f ⁅x,y⁆)) := by
  simp only [bracket,cx_bind,cx_map]

theorem Central.both (p : Central μ) (q : Central ν)
    (g : G) (f : G → G → ℂ) :
    cx μ (fun x => cx ν fun y => f (g*x*g⁻¹) (g*y*g⁻¹)) =
      cx μ (fun x => cx ν (f x)) := by
  simp_rw [q g]
  exact p g (fun x => cx ν (f x))

theorem Central.bracket (p : Central μ) (q : Central ν) : Central (Width.bracket μ ν) := by
  intro g f
  rw [cx_bracket,cx_bracket,← p.both q g (fun x y => f ⁅x,y⁆)]
  exact cx_congr _ fun x => cx_congr _ fun y =>
    congrArg f (map_commutatorElement (MulAut.conj g) x y)

theorem Central.product (p : Central μ) (q : Central ν) : Central (convolve μ ν) := by
  intro g f
  rw [Testing.cx_convolve,Testing.cx_convolve,← p.both q g (fun x y => f (x*y))]
  exact cx_congr _ fun x => cx_congr _ fun y => congrArg f (map_mul (MulAut.conj g) x y)

variable [Fintype G]

theorem uniform (f : G → ℂ) :
    cx (unif G) f = (Fintype.card G : ℂ)⁻¹ * ∑ g, f g := by
  simp only [HS.cx_all,mass_unif,one_div,Complex.ofReal_inv,Complex.ofReal_natCast,mul_sum]

theorem central_uniform : Central (unif G) := by
  intro g f
  rw [uniform,uniform]
  exact congrArg _ (Fintype.sum_equiv (MulAut.conj g).toEquiv _ f (fun _ => rfl))

end BabaiDiameter.Width
