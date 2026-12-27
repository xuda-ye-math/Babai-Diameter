import BabaiDiameter.Moments.Mixed

/-! Pair two independent design rows in order to detect absolute complex moments. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate

variable {I α : Type*} [Fintype I] {ν : Law (I → ℂ)}

abbrev Draw (I : Type*) := (I → ℂ) × (I → ℂ)

noncomputable def feature (u : I → ℂ) (s : Draw I) := (s.1 ⬝ᵥ u)*conj (s.2 ⬝ᵥ u)

theorem cx_paired (μ : Law α) (f : α → ℂ) :
    cx (μ.prod μ) (fun s => f s.1 * conj (f s.2)) = (‖cx μ f‖^2 : ℝ) := by
  rw [cx_prod]
  simp only [cx_left,cx_conj,cx_right]
  rw [mul_comm,norm_as_square]

theorem feature_pair (u v : I → ℂ) (s : Draw I) :
    conj (feature u s) * feature v s =
      (conj (s.1 ⬝ᵥ u)*(s.1 ⬝ᵥ v))*conj (conj (s.2 ⬝ᵥ u)*(s.2 ⬝ᵥ v)) := by
  simp only [feature,map_mul,starRingEnd_self_apply]
  ring

theorem feature_quad (u v w : I → ℂ) (s : Draw I) :
    conj (feature u s)^2 * feature v s * feature w s =
      (conj (s.1 ⬝ᵥ u)^2*(s.1 ⬝ᵥ v)*(s.1 ⬝ᵥ w))*
        conj (conj (s.2 ⬝ᵥ u)^2*(s.2 ⬝ᵥ v)*(s.2 ⬝ᵥ w)) := by
  simp only [feature,map_mul,map_pow,starRingEnd_self_apply]
  ring

namespace Design
variable (h : Design ν)
include h

theorem feature_two (u v : I → ℂ) :
    cx (ν.prod ν) (fun s => conj (feature u s)*feature v s) = (‖ip u v‖^2:ℝ) := by
  simp only [feature_pair]
  exact (cx_paired ν (fun g => conj (g ⬝ᵥ u)*(g ⬝ᵥ v))).trans (by rw [h.covariance])

theorem feature_four (u v w : I → ℂ) :
    cx (ν.prod ν) (fun s => conj (feature u s)^2*feature v s*feature w s) =
      (4*‖ip u v‖^2*‖ip u w‖^2 : ℝ) := by
  simp only [feature_quad]
  refine (cx_paired ν (fun g => conj (g ⬝ᵥ u)^2*(g ⬝ᵥ v)*(g ⬝ᵥ w))).trans ?_
  rw [h.repeated,norm_mul,norm_mul,Complex.norm_ofNat]
  congr 1
  ring

theorem weighted_row (u v : I → ℂ) {w : I → ℂ} (hw : l2Norm w = 1) (τ : ℝ) :
    cx ν (fun g => ((1+τ*‖g ⬝ᵥ w‖^2:ℝ):ℂ) * (conj (g ⬝ᵥ u)*(g ⬝ᵥ v))) =
      (1+(τ:ℂ))*ip u v + τ*(ip u w*ip w v) := by
  have eq (g : I → ℂ) :
      ((1+τ*‖g ⬝ᵥ w‖^2:ℝ):ℂ) * (conj (g ⬝ᵥ u)*(g ⬝ᵥ v)) =
      conj (g ⬝ᵥ u)*(g ⬝ᵥ v) +
        τ * (conj (g ⬝ᵥ u)*(g ⬝ᵥ v)*(conj (g ⬝ᵥ w)*(g ⬝ᵥ w))) := by
    rw [norm_as_square,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  simp only [eq,cx_add,cx_left,h.covariance,h.mixed,ip_self,hw,one_pow,Complex.ofReal_one]
  ring

noncomputable def weight (w : I → ℂ) (τ : ℝ) (s : Draw I) := 1+τ*‖s.1 ⬝ᵥ w‖^2

theorem weighted_pair (u v : I → ℂ) {w : I → ℂ} (hw : l2Norm w = 1) (τ : ℝ) :
    cx (ν.prod ν) (fun s => (weight w τ s:ℂ)*(conj (feature u s)*feature v s)) =
      ((1+(τ:ℂ))*ip u v + τ*(ip u w*ip w v))*conj (ip u v) := by
  rw [cx_prod]
  simp only [feature_pair,weight,← mul_assoc]
  have pair := h.weighted_row u v hw τ
  simp only [mul_assoc] at pair ⊢
  simp only [cx_left,cx_conj,h.covariance]
  simp only [← mul_assoc] at pair ⊢
  rw [cx_right,pair]

end Design
end BabaiDiameter.Moments
