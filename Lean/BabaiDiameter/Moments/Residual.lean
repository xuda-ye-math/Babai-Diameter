import BabaiDiameter.Moments.Observe
import BabaiDiameter.Moments.Lower

/-! Partial contractions and conditional energies of the remaining polynomial. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {I α : Type*} [Fintype I] {ν : Law (I → ℂ)} {r n : ℕ}
  (μ : Law α) (v : α → I → ℂ) (c : α → ℂ)

noncomputable def extend (x : Tape I r) (i : α) := c i * kernel (v i) x
noncomputable def update (s : Draw I) (i : α) := c i * feature (v i) s
noncomputable def residual (ν : Law (I → ℂ)) (n : ℕ) :=
  (tapeLaw ν n).ex fun x => ‖polynomial μ v c x‖^2

theorem residual_nn (ν : Law (I → ℂ)) (n : ℕ) : 0 ≤ residual μ v c ν n :=
  Law.ex_nonneg _ _ fun _ => sq_nonneg _

theorem extend_snoc (x : Tape I r) (s : Draw I) :
    extend v c (Radial.append x s) = update v (extend v c x) s := by
  funext i
  simp only [extend,update,kernel_snoc,mul_assoc]

theorem extend_zero (x : Tape I 0) : extend v c x = c := by
  funext i
  simp [extend,kernel]

theorem polynomial_append (x : Tape I r) (y : Tape I n) :
    polynomial μ v c (Fin.append x y) = polynomial μ v (extend v c x) y := by
  simp only [polynomial,kernel_append,extend,mul_assoc]

theorem polynomial_swap (x : Tape I r) (y : Tape I n) :
    polynomial μ v (extend v c x) y = polynomial μ v (extend v c y) x := by
  unfold polynomial extend
  exact cx_congr μ fun _ => mul_right_comm _ _ _

theorem polynomial_snoc (x : Tape I r) (s : Draw I) :
    polynomial μ v c (Radial.append x s) = polynomial μ v (update v c s) x := by
  simp only [polynomial,update,kernel_snoc]
  exact cx_congr μ fun _ => by ring

theorem polynomial_update (x : Tape I r) (s : Draw I) :
    polynomial μ v (update v c s) x = paired μ v (extend v c x) s := by
  unfold polynomial paired extend update
  exact cx_congr μ fun _ => mul_right_comm _ _ _

theorem residual_zero (ν : Law (I → ℂ)) : residual μ v c ν 0 = ‖cx μ c‖^2 := by
  simp only [residual,polynomial,kernel,univ_eq_empty,prod_empty,mul_one,Law.ex_const]

theorem residual_last (ν : Law (I → ℂ)) (x : Tape I n) :
    residual μ v (extend v c x) ν 0 = ‖polynomial μ v c x‖^2 := residual_zero _ _ _ _

theorem residual_add (ν : Law (I → ℂ)) (r k : ℕ) :
    residual μ v c ν (r+k) =
      (tapeLaw ν r).ex fun x => residual μ v (extend v c x) ν k := by
  unfold residual tapeLaw
  rw [ex_append]
  simp only [polynomial_append]

theorem residual_step (ν : Law (I → ℂ)) (n : ℕ) :
    residual μ v c ν (n+1) =
      (ν.prod ν).ex fun s => residual μ v (update v c s) ν n := by
  unfold residual tapeLaw
  rw [Radial.ex_snoc,Law.ex_comm]
  simp only [polynomial_snoc]

theorem residual_flux (ν : Law (I → ℂ)) (n : ℕ) :
    (fun s => residual μ v (update v c s) ν n) =
      flux μ v (tapeLaw ν n) (extend v c) := by
  funext s
  simp only [residual,polynomial_update,flux]

theorem residual_as_flux (ν : Law (I → ℂ)) (n : ℕ) :
    residual μ v c ν (n+1) = (ν.prod ν).ex (flux μ v (tapeLaw ν n) (extend v c)) := by
  rw [residual_step,residual_flux]

namespace Design
variable (h : Design ν)
include h

theorem step_four (n : ℕ) :
    ((ν.prod ν).ex fun s => residual μ v (update v c s) ν n ^ 2) ≤
      4 * residual μ v c ν (n+1)^2 := by
  rw [residual_as_flux]
  simpa only [← residual_flux] using h.flux_upper μ v (tapeLaw ν n) (extend v c)

theorem step_six (n : ℕ) :
    ((ν.prod ν).ex fun s => residual μ v (update v c s) ν n ^ 3) ≤
      36 * residual μ v c ν (n+1)^3 := by
  rw [residual_as_flux]
  simpa only [← residual_flux] using h.flux_cube μ v (tapeLaw ν n) (extend v c)

end Design
end BabaiDiameter.Moments
