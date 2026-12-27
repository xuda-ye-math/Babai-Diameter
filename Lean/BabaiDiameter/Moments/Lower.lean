import BabaiDiameter.Moments.Tape
import BabaiDiameter.Moments.Fubini

/-! The fourth moment of the sample polynomial detects a small gap between two moments. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {I α : Type*} [Fintype I] {ν : Law (I → ℂ)} {n : ℕ}
  (μ : Law α) (v : α → I → ℂ)

noncomputable def correlation (m : ℕ) := μ.ex fun i => μ.ex fun j => ‖ip (v i) (v j)‖^m

noncomputable def polynomial (c : α → ℂ) (x : Tape I n) :=
  cx μ (fun i => c i * kernel (v i) x)

noncomputable def plain (x : Tape I n) := cx μ (fun i => kernel (v i) x)

noncomputable def twin (x : Tape I n) := cx μ (fun i => kernel (v i) x ^ 2)

theorem plain_eq (x : Tape I n) : polynomial μ v (fun _ => 1) x = plain μ v x := by
  simp only [plain,polynomial,one_mul]

theorem correlation_nonneg (m : ℕ) : 0 ≤ correlation μ v m :=
  μ.ex_nonneg _ fun _ => μ.ex_nonneg _ fun _ => by positivity

namespace Design
variable (h : Design ν)
include h

theorem plain_second (n : ℕ) :
    ((tapeLaw ν n).ex fun x => ‖plain μ v x‖^2) = correlation μ v (2*n) := by
  apply Complex.ofReal_injective
  unfold plain
  rw [cx_mass]
  simp only [h.kernel_two,cx_real,correlation]

theorem twin_second (n : ℕ) :
    ((tapeLaw ν n).ex fun x => ‖twin μ v x‖^2) = 4^n * correlation μ v (4*n) := by
  have eq (a b : I → ℂ) :
      cx (tapeLaw ν n) (fun x => conj (kernel a x ^ 2)*kernel b x ^ 2) =
        (4^n*‖ip a b‖^(4*n):ℝ) := by
    simp only [map_pow,show ∀ z w : ℂ, z^2*w^2=z^2*w*w by intros; ring,h.kernel_four]
    rw [mul_assoc,← pow_add,show 2*n+2*n=4*n by omega]
  apply Complex.ofReal_injective
  unfold twin
  rw [cx_mass]
  simp only [eq,cx_real,Law.ex_const_mul,correlation]

theorem twin_mixed (n : ℕ) :
    4^n * (correlation μ v (2*n))^2 ≤
      ‖cx (tapeLaw ν n) (fun x => conj (twin μ v x)*plain μ v x^2)‖ := by
  unfold twin plain
  rw [cx_triple_product (tapeLaw ν n) μ (fun x i => kernel (v i) x)]
  simp only [h.kernel_four,cx_real,Law.ex_const_mul]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.ofReal_re]
  let f := fun i => μ.ex fun j => ‖ip (v i) (v j)‖^(2*n)
  have eq (i : α) :
      (μ.ex fun j => 4^n*‖ip (v i) (v j)‖^(2*n) * f i) = 4^n * (f i)^2 := by
    rw [Law.ex_mul_const,Law.ex_const_mul,mul_assoc,sq]
  change 4^n * (μ.ex f)^2 ≤ μ.ex (fun i => μ.ex fun j => 4^n*‖ip (v i) (v j)‖^(2*n) * f i)
  simp only [eq,Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left (μ.ex_sq_le f) (by positivity)

theorem fourth_lower (n : ℕ) :
    4^n * correlation μ v (2*n)^4 ≤
      correlation μ v (4*n)*((tapeLaw ν n).ex fun x => ‖plain μ v x‖^4) := by
  have le := (pow_le_pow_left₀ (by positivity) (h.twin_mixed μ v n) 2).trans
    (cx_cauchy (tapeLaw ν n) (twin μ v) (fun x => plain μ v x^2))
  simp only [h.twin_second,norm_pow,← pow_mul] at le
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^n by positivity)
  norm_num at le
  linarith only [le]

end Design
end BabaiDiameter.Moments
