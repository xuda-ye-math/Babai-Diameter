import BabaiDiameter.HS.Average
import BabaiDiameter.Models.Separation

/-! Operator norm estimates for centered products of matrix-valued random variables. -/
set_option autoImplicit false
namespace BabaiDiameter.Correction
open Matrix HS
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Group G] [Fintype I] {δ : ℝ}

variable {α : Type*} (μ : Law α)

theorem op_avg {f : α → Matrix I I ℂ} (h : ∀ x, (f x).opNorm ≤ δ) :
    (avg μ f).opNorm ≤ δ := by
  refine (opNorm_sum_le μ.support (fun x => μ.mass x • f x)).trans ?_
  simpa only [opNorm_real_smul,abs_of_nonneg (μ.mass_nonneg _),Law.ex_eq_sum_support]
    using μ.ex_le_const h

theorem close_avg {f : α → Matrix I I ℂ} {A : Matrix I I ℂ}
    (h : ∀ x, (f x - A).opNorm ≤ δ) :
    (avg μ f - A).opNorm ≤ δ := by
  simpa only [avg_sub,avg_const] using op_avg μ h

theorem covariance {f g : α → Matrix I I ℂ} {A B : Matrix I I ℂ}
    (h : ∀ x, (f x - A).opNorm ≤ δ) (k : ∀ x, (g x - B).opNorm ≤ δ) :
    (avg μ (fun x => f x * g x) - avg μ f * avg μ g).opNorm ≤ 2*δ^2 := by
  have eq : avg μ (fun x => (f x - A) * (g x - avg μ g)) =
      avg μ (fun x => f x*g x) - avg μ f*avg μ g := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,avg_sub,avg_const,← avg_mul,← mul_avg,
      sub_sub_sub_cancel_right]
  rw [← eq]
  apply op_avg
  intro x
  have e := opNorm_sub_le_add_sub (g x) B (avg μ g)
  rw [opNorm_sub_comm B] at e
  have u := e.trans (add_le_add (k x) (close_avg μ k))
  exact (opNorm_mul_le_of_le (h x) u).trans_eq (by ring)

end BabaiDiameter.Correction
