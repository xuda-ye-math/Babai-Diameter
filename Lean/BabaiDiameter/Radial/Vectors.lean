import BabaiDiameter.Smoothing.Pairing

/-! Centering complex vectors with the underlying real inner product. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix Finset
variable {I α : Type*} [Fintype I] [Fintype α]

noncomputable def dot (u v : I → ℂ) := (star u ⬝ᵥ v).re

theorem dot_abs (u v : I → ℂ) : |dot u v| ≤ l2Norm u * l2Norm v :=
  (Complex.abs_re_le_norm _).trans (norm_star_dotProduct_le _ _)

theorem dot_self (v : I → ℂ) : dot v v = l2Norm v^2 := (l2Norm_sq_eq_re v).symm

theorem dot_adjoint (A : Matrix I I ℂ) (u v : I → ℂ) :
    dot u (A *ᵥ v) = dot (Aᴴ *ᵥ u) v := by
  simp only [dot,dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]

theorem dot_smul (u v : I → ℂ) (c : ℝ) : dot u (c • v) = c * dot u v := by
  simp only [dot,dotProduct_smul,Complex.smul_re,smul_eq_mul]

theorem dot_sub (u v w : I → ℂ) : dot u (v-w) = dot u v - dot u w := by
  simp only [dot,dotProduct_sub,Complex.sub_re]

theorem add_sq (u v : I → ℂ) :
    l2Norm (u+v)^2 = l2Norm u^2 + 2*dot u v + l2Norm v^2 := l2Norm_add_sq _ _

noncomputable def mean (μ : Law α) (f : α → I → ℂ) := ∑ x, μ.mass x • f x

noncomputable def centered (μ : Law α) (f : α → I → ℂ) (x : α) := f x - mean μ f

noncomputable def energy (μ : Law α) (f : α → I → ℂ) := μ.ex fun x => l2Norm (f x)^2

variable (μ : Law α) (f g : α → I → ℂ)

theorem dot_mean (v : I → ℂ) : dot v (mean μ f) = μ.ex (fun x => dot v (f x)) := by
  simp only [mean,dot,dotProduct_sum,dotProduct_smul,Complex.re_sum,Complex.smul_re,
    smul_eq_mul,Law.ex_eq_sum_mass]

theorem norm_mean : l2Norm (mean μ f) ≤ μ.ex (fun x => l2Norm (f x)) := by
  unfold mean
  apply (l2Norm_sum_le _ _).trans_eq
  simp only [l2Norm_real_smul,abs_of_nonneg (μ.mass_nonneg _),Law.ex_eq_sum_mass]

theorem sq_mean : l2Norm (mean μ f)^2 ≤ energy μ f :=
  (pow_le_pow_left₀ (l2Norm_nonneg _) (norm_mean μ f) 2).trans (μ.ex_sq_le _)

omit [Fintype I] in
theorem mean_const (v : I → ℂ) : mean μ (fun _ => v) = v := by
  rw [mean,← sum_smul,μ.sum_mass,one_smul]

omit [Fintype I] in
theorem mean_sub : mean μ (fun x => f x - g x) = mean μ f - mean μ g := by
  simp only [mean,smul_sub,sum_sub_distrib]

omit [Fintype I] in
theorem mean_centered : mean μ (centered μ f) = 0 := by
  unfold centered
  rw [mean_sub,mean_const,sub_self]

omit [Fintype I] in
theorem centered_sub : centered μ (fun x => f x - g x) =
    fun x => centered μ f x - centered μ g x := by
  funext x
  simp only [centered,mean_sub]
  abel

theorem mean_mulVec (P : Matrix I I ℂ) :
    mean μ (fun x => P *ᵥ f x) = P *ᵥ mean μ f := by
  simp only [mean,mulVec_sum,mulVec_smul]

theorem mulVec_centered (P : Matrix I I ℂ) :
    (fun x => P *ᵥ centered μ f x) = centered μ (fun x => P *ᵥ f x) := by
  funext x
  simp only [centered,mulVec_sub,mean_mulVec]

omit [Fintype α] in
theorem energy_nonneg : 0 ≤ energy μ f := μ.ex_nonneg _ fun _ => sq_nonneg _

theorem variance : energy μ (centered μ f) = energy μ f - l2Norm (mean μ f)^2 := by
  have h (x : α) : l2Norm (centered μ f x)^2 =
      l2Norm (mean μ f)^2 - 2*dot (mean μ f) (f x) + l2Norm (f x)^2 := by
    rw [centered,l2Norm_sub_comm,l2Norm_sub_sq]
    rfl
  simp only [energy,h,Law.ex_add,Law.ex_sub,Law.ex_const,Law.ex_const_mul,
    ← dot_mean μ f (mean μ f),dot_self]
  ring

theorem energy_centered_le : energy μ (centered μ f) ≤ energy μ f := by
  rw [variance]
  exact sub_le_self _ (sq_nonneg _)

theorem scalar_centered_le (u : I → ℂ) :
    (μ.ex fun x => dot u (centered μ f x)^2) ≤ μ.ex (fun x => dot u (f x)^2) := by
  simp only [centered,dot_sub,dot_mean]
  exact (μ.variance_eq (fun x => dot u (f x))).le.trans (sub_le_self _ (sq_nonneg _))

theorem centered_bound {B : ℝ} (h : ∀ x, l2Norm (f x) ≤ B) (x : α) :
    l2Norm (centered μ f x) ≤ 2*B := by
  exact (l2Norm_sub_le _ _).trans ((add_le_add (h x) ((norm_mean μ f).trans
    (μ.ex_le_const h))).trans_eq (two_mul _).symm)

end BabaiDiameter.Radial
