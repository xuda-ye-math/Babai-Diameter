import BabaiDiameter.Moments.Design

/-! Directional, radial, and mixed moments under a finite complex design. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {I : Type*} [Fintype I] {ν : Law (I → ℂ)}
noncomputable def ip (u v : I → ℂ) := star u ⬝ᵥ v

theorem ip_self (u : I → ℂ) : ip u u = (l2Norm u ^ 2 : ℝ) := star_dotProduct_self_eq_l2Norm_sq _

theorem ip_swap (u v : I → ℂ) : ip u v = conj (ip v u) := Matrix.star_dotProduct _ _

theorem ip_norm (u v : I → ℂ) : ‖ip u v‖ ≤ l2Norm u*l2Norm v :=
  norm_star_dotProduct_le _ _

theorem ip_smul (c : ℝ) (u v : I → ℂ) : ip u (c • v) = c • ip u v :=
  dotProduct_smul _ _ _

theorem norm_ip_smul (c : ℝ) (u v : I → ℂ) : ‖ip u (c • v)‖ = |c| * ‖ip u v‖ := by
  rw [ip_smul,norm_smul,Real.norm_eq_abs]

theorem ip_pairing (u v : I → ℂ) : pairing univ u v = ip u v := rfl

namespace Design
variable (h : Design ν)
include h

theorem covariance (u v : I → ℂ) : cx ν (fun g => conj (g ⬝ᵥ u)*(g ⬝ᵥ v)) = ip u v :=
  h.two _ _

theorem mixed (u v w z : I → ℂ) :
    cx ν (fun g => conj (g ⬝ᵥ u)*(g ⬝ᵥ v)*(conj (g ⬝ᵥ w)*(g ⬝ᵥ z))) =
      ip u v*ip w z + ip u z*ip w v := h.four _ _ _ _

theorem repeated (u v w : I → ℂ) :
    cx ν (fun g => conj (g ⬝ᵥ u)^2*(g ⬝ᵥ v)*(g ⬝ᵥ w)) = 2*ip u v*ip u w := by
  have eq : ∀ g : I → ℂ, conj (g ⬝ᵥ u)^2*(g ⬝ᵥ v)*(g ⬝ᵥ w) =
      conj (g ⬝ᵥ u)*(g ⬝ᵥ v)*(conj (g ⬝ᵥ u)*(g ⬝ᵥ w)) := by intro; ring
  simp only [eq,h.mixed]
  ring

theorem second (u : I → ℂ) : (ν.ex fun g => ‖g ⬝ᵥ u‖^2) = l2Norm u^2 := by
  rw [h.sq,l2Norm_sq]
  rfl

theorem radial_four (u : I → ℂ) : (ν.ex fun g => ‖g ⬝ᵥ u‖^4) = 2*l2Norm u^4 := by
  rw [h.fourth,show size univ u = l2Norm u^2 from (l2Norm_sq u).symm]
  ring

theorem radial_six (u : I → ℂ) : (ν.ex fun g => ‖g ⬝ᵥ u‖^6) ≤ 6*l2Norm u^6 := by
  apply (h.six u).trans_eq
  rw [show size univ u = l2Norm u^2 from (l2Norm_sq u).symm]
  ring

theorem mixed_sq (u v : I → ℂ) : (ν.ex fun g => ‖g ⬝ᵥ u‖^2 * ‖g ⬝ᵥ v‖^2) =
    l2Norm u^2*l2Norm v^2 + ‖ip u v‖^2 := by
  have eq := h.mixed u u v v
  rw [ip_self,ip_self,ip_swap v u,mul_comm (ip u v),norm_as_square] at eq
  simp only [norm_as_square,← Complex.ofReal_mul,cx_real] at eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add]
  exact eq

theorem mixed_six (u : I → ℂ) {w : I → ℂ} (hw : l2Norm w = 1) :
    (ν.ex fun a => ‖a ⬝ᵥ u‖^2 * ‖a ⬝ᵥ w‖^4) ≤ 6*l2Norm u^2 := by
  by_cases hz : l2Norm u = 0
  · rw [l2Norm_eq_zero.mp hz]
    simp
  let B := l2Norm u^2
  have bp : 0 < B := sq_pos_of_ne_zero hz
  have est (a : I → ℂ) : 3*B^2 * (‖a ⬝ᵥ u‖^2 * ‖a ⬝ᵥ w‖^4) ≤
      ‖a ⬝ᵥ u‖^6 + 2*B^3*‖a ⬝ᵥ w‖^6 := by
    have p : 0 ≤ ‖a ⬝ᵥ u‖^2 + 2*B*‖a ⬝ᵥ w‖^2 := by positivity
    linarith only [mul_nonneg (sq_nonneg (‖a ⬝ᵥ u‖^2-B*‖a ⬝ᵥ w‖^2)) p]
  have le := ν.ex_mono est
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_const_mul] at le
  have ls := h.radial_six w
  rw [hw,one_pow,mul_one] at ls
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*B^2)
  have up : (ν.ex fun g => ‖g ⬝ᵥ u‖^6) ≤ 6*B^3 := by
    unfold B; exact (h.radial_six u).trans_eq (by ring)
  change _ ≤ 3*B^2*(6*B)
  linarith only [up,le,mul_le_mul_of_nonneg_left ls (by positivity : 0 ≤ B^3)]

end Design
end BabaiDiameter.Moments
