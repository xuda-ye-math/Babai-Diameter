import BabaiDiameter.Caps.Weighted

/-! Expand the weighted second moment as a bilinear form in the original samples. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
open Design
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)} {τ : ℝ} {w : I → ℂ}
  (μ : Law α) (v : α → I → ℂ) (c : α → ℂ)

noncomputable def modified (w : I → ℂ) (τ : ℝ) (u v : I → ℂ) :=
  ((1+(τ:ℂ))*ip u v + τ*(ip u w*ip w v))*conj (ip u v)

theorem tested_pair (h : Design ν) (hw : l2Norm w = 1) (τ : ℝ) (u v : I → ℂ) (k : ℕ) :
    cx (tapeLaw ν k) (fun x => (tests w τ x:ℂ)*(conj (kernel u x)*kernel v x)) =
      modified w τ u v ^ k := by
  simp only [tests,kernel,Complex.ofReal_prod,map_prod,← prod_mul_distrib,tapeLaw]
  rw [cx_prod_iid (ν.prod ν) (fun s =>
    (weight w τ s:ℂ)*(conj (feature u s)*feature v s)),h.weighted_pair _ _ hw]
  rfl

theorem fixed_expand (h : Design ν) (hw : l2Norm w = 1) (tp : 0 ≤ τ) (r k : ℕ) :
    (fixedValue μ v c ν r (test w τ (n:=k)):ℂ) =
      cx μ (fun i => cx μ (fun j => conj (c i)*c j *
        ((‖ip (v i) (v j)‖^(2*r):ℝ):ℂ) * modified w τ (v i) (v j)^k)) := by
  let ρ := (tapeLaw ν k).prod (tapeLaw ν r)
  let f := fun p : Tape I k × Tape I r => fun i => c i * kernel (v i) p.1 * kernel (v i) p.2
  have eq : fixedValue μ v c ν r (test w τ (n:=k)) =
      ρ.ex (fun p => tests w τ p.1 * ‖cx μ (f p)‖^2) := by
    simp only [ρ,Law.ex_prod,Law.ex_const_mul,fixedValue,test_square _ tp,residual,polynomial,
      extend,f,tests]
    exact Law.ex_congr _ fun _ => mul_comm _ _
  rw [eq,cx_mass_weight]
  refine cx_congr _ fun i => cx_congr _ fun j => ?_
  have p (s : Tape I k × Tape I r) :
      (tests w τ s.1:ℂ)*(conj (f s i)*f s j) =
      conj (c i)*c j *
        ((tests w τ s.1:ℂ)*(conj (kernel (v i) s.1)*kernel (v j) s.1)) *
        (conj (kernel (v i) s.2)*kernel (v j) s.2) := by
    simp only [f,map_mul]
    ring
  simp only [p,ρ,cx_prod,cx_left,h.kernel_two,cx_right,tested_pair h hw]
  ring

theorem residual_expand (h : Design ν) (n : ℕ) :
    (residual μ v c ν n:ℂ) = cx μ (fun i => cx μ (fun j =>
      conj (c i) * c j * ((‖ip (v i) (v j)‖^(2*n):ℝ):ℂ))) := by
  unfold residual polynomial
  rw [cx_mass]
  refine cx_congr _ fun i => cx_congr _ fun j => ?_
  rw [← h.kernel_two,← cx_left]
  exact cx_congr _ fun x => by rw [map_mul]; ring

end BabaiDiameter.Moments
