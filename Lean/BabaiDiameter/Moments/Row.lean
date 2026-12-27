import BabaiDiameter.Moments.Mixture

/-! A near-maximal fourth moment forces a direction of large mean square projection. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α β I : Type*} [Fintype I] {ν : Law (I → ℂ)}
  (μ : Law α) (u : α → I → ℂ)

noncomputable def mass := μ.ex (fun a => l2Norm (u a)^2)
noncomputable def row (g : I → ℂ) := μ.ex (fun a => ‖g ⬝ᵥ u a‖^2)
noncomputable def capture (w : I → ℂ) := μ.ex (fun a => ‖ip (u a) w‖^2)

theorem mass_nonneg : 0 ≤ mass μ u := μ.ex_nonneg _ fun _ => sq_nonneg _
theorem row_nonneg (g : I → ℂ) : 0 ≤ row μ u g := μ.ex_nonneg _ fun _ => sq_nonneg _

theorem capture_le (w : I → ℂ) : capture μ u w ≤ mass μ u*l2Norm w^2 := by
  rw [capture,mass,← Law.ex_mul_const]
  exact μ.ex_mono fun a =>
    (pow_le_pow_left₀ (norm_nonneg _) (ip_norm (u a) w) 2).trans_eq (mul_pow _ _ _)

theorem pair_ex (ν : Law β) (f : β → α → ℝ) :
    (ν.ex fun b => (μ.ex (f b))^2) =
      μ.ex fun i => μ.ex fun j => ν.ex fun b => f b i * f b j := by
  rw [Law.ex_comm μ]
  simp only [← Law.ex_comm ν μ]
  simp only [Law.ex_const_mul,Law.ex_mul_const,sq]

namespace Design
variable (h : Design ν)
include h

theorem row_mean : ν.ex (row μ u) = mass μ u := by
  unfold row
  rw [Law.ex_comm]
  exact μ.ex_congr fun x => h.second _

theorem row_sq : (ν.ex fun g => row μ u g ^ 2) = (mass μ u)^2 + μ.ex (fun x => capture μ u (u x)) := by
  unfold row capture
  rw [pair_ex]
  simp only [h.mixed_sq,Law.ex_add,Law.ex_const_mul,Law.ex_mul_const]
  rw [Law.ex_comm μ μ (fun i j => ‖ip (u i) (u j)‖^2)]
  rw [mass,sq]

theorem row_upper : (ν.ex fun g => row μ u g ^ 2) ≤ 2 * (mass μ u)^2 := by
  rw [h.row_sq]
  have b := μ.ex_mono (fun a => capture_le μ u (u a))
  rw [Law.ex_const_mul] at b
  change _ ≤ mass μ u * mass μ u at b
  linarith only [b]

theorem row_cube : (ν.ex fun g => row μ u g ^ 3) ≤ 6 * (mass μ u)^3 := by
  refine mixture_cube μ (f:=fun g a => ‖g ⬝ᵥ u a‖^2) (q:=fun a => l2Norm (u a)^2)
    (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => h.second _) ?_
  intro a
  simp only [← pow_mul]
  exact h.radial_six _

theorem observe {δ : ℝ} 
    (large : (2-δ)*mass μ u^2 < ν.ex (fun g => row μ u g^2)) :
    ∃ w, l2Norm w = 1 ∧ (1-δ)*mass μ u < capture μ u w := by
  by_contra! no
  have bound (x : α) : capture μ u (u x) ≤ (1-δ)*mass μ u*l2Norm (u x)^2 := by
    by_cases hz : l2Norm (u x) = 0
    · apply (capture_le _ _ _).trans
      simp [hz]
    have p := (l2Norm_nonneg (u x)).lt_of_ne (Ne.symm hz)
    have inv : 0 < (l2Norm (u x))⁻¹ := inv_pos.mpr p
    let w := (l2Norm (u x))⁻¹ • u x
    have hw : l2Norm w = 1 := by
      unfold w; rw [l2Norm_real_smul,abs_of_pos inv,inv_mul_cancel₀ hz]
    have e : capture μ u w = (l2Norm (u x))⁻¹ ^ 2 * capture μ u (u x) := by
      simp only [w,capture,norm_ip_smul,abs_of_pos inv,mul_pow,Law.ex_const_mul]
    have b := no w hw
    rw [e,inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm] at b
    exact b
  have b := μ.ex_mono bound
  rw [Law.ex_const_mul] at b
  rw [h.row_sq] at large
  change _ ≤ (1-δ)*mass μ u*mass μ u at b
  linarith only [b,large]

end Design
end BabaiDiameter.Moments
