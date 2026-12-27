import BabaiDiameter.Moments.Slot
import BabaiDiameter.Radial.Paths

/-! Independent paired rows and tensor product features. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
open Radial
variable {α I : Type*} {n r k : ℕ}

theorem sample_add (μ : Law α) (r k : ℕ) :
    sample μ (r+k) = ((sample μ r).prod (sample μ k)).map (Fin.appendEquiv r k) := by
  apply Law.eq_map_of_mass_equiv
  rintro ⟨x,y⟩
  simp only [sample,Law.mass_prod,Law.mass_pi]
  rw [Fin.prod_univ_add]
  change (∏ i : Fin r, μ.mass (Fin.append x y (i.castAdd k))) *
    (∏ i : Fin k, μ.mass (Fin.append x y (i.natAdd r))) = _
  simp only [Fin.append_left,Fin.append_right]

theorem ex_append (μ : Law α) (r k : ℕ) (f : Path α (r+k) → ℝ) :
    (sample μ (r+k)).ex f =
      (sample μ r).ex fun x => (sample μ k).ex fun y => f (Fin.append x y) := by
  rw [sample_add,Law.ex_map,Law.ex_prod]
  rfl

theorem cx_append (μ : Law α) (r k : ℕ) (f : Path α (r+k) → ℂ) :
    cx (sample μ (r+k)) f =
      cx (sample μ r) (fun x => cx (sample μ k) (fun y => f (Fin.append x y))) := by
  rw [sample_add,cx_map,cx_prod]
  rfl

theorem cx_prod_iid (μ : Law α) (f : α → ℂ) (n : ℕ) :
    cx (sample μ n) (fun x => ∏ i, f (x i)) = (cx μ f)^n := by
  induction n with
  | zero => simp only [univ_eq_empty,prod_empty,cx_const,pow_zero]
  | succ n ih =>
    have h (φ : Path α (n+1) → ℂ) :
        cx (sample μ (n+1)) φ =
          cx (sample μ n) (fun x => cx μ (fun a => φ (Radial.append x a))) := by
      rw [sample,Law.pi_finSnoc,cx_bind]
      simp only [cx_map]
      rfl
    rw [h,pow_succ]
    simp only [Fin.prod_univ_castSucc,Radial.append,Fin.snoc_castSucc,Fin.snoc_last,
      cx_left,cx_right,ih]

variable [Fintype I] {ν : Law (I → ℂ)}

abbrev Tape (I : Type*) (n : ℕ) := Radial.Path (Draw I) n

noncomputable def tapeLaw (ν : Law (I → ℂ)) (n : ℕ) := sample (ν.prod ν) n

noncomputable def kernel (u : I → ℂ) (x : Tape I n) := ∏ i, feature u (x i)

theorem kernel_append (u : I → ℂ) (x : Tape I r) (y : Tape I k) :
    kernel u (Fin.append x y) = kernel u x * kernel u y := by
  unfold kernel
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem kernel_snoc (u : I → ℂ) (x : Tape I n) (s : Draw I) :
    kernel u (Radial.append x s) = kernel u x * feature u s := by
  simp only [kernel,Fin.prod_univ_castSucc,Radial.append,Fin.snoc_castSucc,Fin.snoc_last]

namespace Design
variable (h : Design ν)
include h

theorem kernel_two (u v : I → ℂ) (n : ℕ) :
    cx (tapeLaw ν n) (fun x => conj (kernel u x)*kernel v x) =
      (‖ip u v‖^(2*n):ℝ) := by
  simp only [kernel,map_prod,← prod_mul_distrib,tapeLaw]
  rw [cx_prod_iid (ν.prod ν) (fun s => conj (feature u s)*feature v s),h.feature_two,
    pow_mul,← Complex.ofReal_pow]

theorem kernel_four (u v w : I → ℂ) (n : ℕ) :
    cx (tapeLaw ν n) (fun x => conj (kernel u x)^2*kernel v x*kernel w x) =
      (4^n*‖ip u v‖^(2*n)*‖ip u w‖^(2*n):ℝ) := by
  simp only [kernel,map_prod,← prod_pow,← prod_mul_distrib,tapeLaw]
  rw [cx_prod_iid (ν.prod ν) (fun s => conj (feature u s)^2*feature v s*feature w s),
    h.feature_four,← Complex.ofReal_pow,mul_pow,mul_pow,pow_mul,pow_mul]

end Design
end BabaiDiameter.Moments
