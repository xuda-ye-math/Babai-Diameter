import BabaiDiameter.Moments.Test

/-! Conditioning on either member of a paired row leaves a linear functional. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α β I : Type*} [Fintype I] (μ : Law α) (v : α → I → ℂ)

noncomputable def sumVec (c : α → ℂ) (i : I) := cx μ (fun a => c a * v a i)

theorem dot_sumVec (c : α → ℂ) (g : I → ℂ) :
    g ⬝ᵥ sumVec μ v c = cx μ (fun a => c a * (g ⬝ᵥ v a)) := by
  simp only [dotProduct,sumVec,← cx_left,← cx_sum,mul_sum]
  exact cx_congr _ fun a => sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def paired (c : α → ℂ) (s : Draw I) :=
  cx μ (fun a => c a * feature (v a) s)

variable (ρ : Law β) (f : β → α → ℂ)

noncomputable def flux (s : Draw I) := ρ.ex fun b => ‖paired μ v (f b) s‖^2

noncomputable def rightVec (g : I → ℂ) (b : β) :=
  sumVec μ v (fun a => conj (f b a * (g ⬝ᵥ v a)))

noncomputable def leftVec (t : (I → ℂ) × β) :=
  sumVec μ v (fun a => f t.2 a * conj (t.1 ⬝ᵥ v a))

theorem as_right (g k : I → ℂ) (b : β) :
    paired μ v (f b) (g,k) = conj (k ⬝ᵥ rightVec μ v f g b) := by
  rw [rightVec,dot_sumVec,← cx_conj]
  simp only [paired,feature,map_mul,starRingEnd_self_apply,mul_assoc]

theorem as_left (g k : I → ℂ) (b : β) :
    paired μ v (f b) (g,k) = g ⬝ᵥ leftVec μ v f (k,b) := by
  rw [leftVec,dot_sumVec]
  exact cx_congr _ fun a => by simp only [feature]; ring

theorem flux_right (g k : I → ℂ) :
    flux μ v ρ f (g,k) = row ρ (rightVec μ v f g) k := by
  simp only [flux,as_right,Complex.norm_conj,row]

theorem flux_left (ν : Law (I → ℂ)) (g : I → ℂ) :
    (ν.ex fun k => flux μ v ρ f (g,k)) = row (ν.prod ρ) (leftVec μ v f) g := by
  simp only [flux,as_left,row,Law.ex_prod]

theorem flux_weight (ν : Law (I → ℂ)) (F : (I → ℂ) → ℝ) :
    ((ν.prod ν).ex fun s => flux μ v ρ f s * F s.1) =
      (ν.ex fun g => row (ν.prod ρ) (leftVec μ v f) g * F g) := by
  rw [Law.ex_prod]
  simp only [Law.ex_mul_const,flux_left]

theorem flux_nonneg (s : Draw I) : 0 ≤ flux μ v ρ f s :=
  ρ.ex_nonneg _ fun _ => sq_nonneg _

namespace Design
variable {ν : Law (I → ℂ)} (h : Design ν)
include h

theorem flux_mass :
    (ν.prod ν).ex (flux μ v ρ f) = mass (ν.prod ρ) (leftVec μ v f) := by
  rw [Law.ex_prod]
  simp only [flux_left,h.row_mean]

theorem right_mass (g : I → ℂ) :
    mass ρ (rightVec μ v f g) = row (ν.prod ρ) (leftVec μ v f) g := by
  rw [← h.row_mean,← flux_left]
  simp only [flux_right]

theorem flux_second :
    ((ν.prod ν).ex fun s => flux μ v ρ f s^2) ≤
      2 * (ν.ex fun g => row (ν.prod ρ) (leftVec μ v f) g^2) := by
  rw [Law.ex_prod,← ν.ex_const_mul]
  apply ν.ex_mono
  intro g
  simp only [flux_right,← h.right_mass]
  exact h.row_upper _ _

theorem flux_upper :
    ((ν.prod ν).ex fun s => flux μ v ρ f s^2) ≤ 4 * ((ν.prod ν).ex (flux μ v ρ f))^2 := by
  rw [h.flux_mass]
  exact (h.flux_second μ v ρ f).trans ((mul_le_mul_of_nonneg_left
    (h.row_upper _ _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem flux_cube :
    ((ν.prod ν).ex fun s => flux μ v ρ f s^3) ≤ 36 * ((ν.prod ν).ex (flux μ v ρ f))^3 := by
  rw [h.flux_mass,Law.ex_prod]
  have le (g : I → ℂ) : (ν.ex fun k => flux μ v ρ f (g,k)^3) ≤
      6 * row (ν.prod ρ) (leftVec μ v f) g^3 := by
    simp only [flux_right,← h.right_mass]
    exact h.row_cube _ _
  apply (ν.ex_mono le).trans
  rw [Law.ex_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.row_cube _ _)
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)

end Design
end BabaiDiameter.Moments
