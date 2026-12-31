import BabaiDiameter.LogLog.GaussGainReference

/-! The finite entropy inequality for an injective pair of labels. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss.Gain
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ G : Type} [Fintype Λ] (H Y : Λ → G)
    (inj : Function.Injective (fun i => (H i,Y i)))
    (B : Finset G) (endpoints : ∀ i, H i ∈ B ∧ Y i ∈ B)

include inj endpoints in
theorem pair_mass (r : G → ℝ) (rp : ∀ g, 0 ≤ r g) (mass : ∑ g ∈ B, r g = 1) :
    ∑ i, r (H i) * r (Y i) ≤ 1 := by
  classical
  let e : Λ → G × G := fun i => (H i,Y i)
  have sub : Finset.univ.image e ⊆ B ×ˢ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr (endpoints i)
  let f : G × G → ℝ := fun p => r p.1 * r p.2
  calc
    _ = ∑ x ∈ Finset.univ.image e, f x := (Finset.sum_image inj.injOn).symm
    _ ≤ ∑ x ∈ B ×ˢ B, f x := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => mul_nonneg (rp _) (rp _))
    _ = 1 := by simp only [Finset.sum_product,f,← Finset.mul_sum,mass,mul_one]

omit [Fintype Λ] in
include endpoints in
theorem labels_nonempty (u : Law Λ) : B.Nonempty :=
  ⟨H u.support_nonempty.choose,(endpoints _).1⟩

include inj endpoints in
theorem pair_entropy (u : Law Λ) (up : ∀ i, 0 < u.mass i) (L : G → ℝ) :
    u.ex (fun i => L (H i) + L (Y i) - log (u.mass i)) ≤
    2*log (∑ g ∈ B, exp (L g)) := by
  let s := ∑ g ∈ B, exp (L g)
  have sp : 0 < s := Finset.sum_pos (fun _ _ => exp_pos _)
    (labels_nonempty H Y B endpoints u)
  let r (g : G) := exp (L g) / s
  have rp : ∀ g, 0 < r g := fun g => div_pos (exp_pos _) sp
  have mass : ∑ g ∈ B, r g = 1 := by
    unfold r
    rw [←Finset.sum_div]
    exact div_self sp.ne'
  have pm := pair_mass H Y inj B endpoints r (fun g => (rp g).le) mass
  have lr (g : G) : log (r g) = L g - log s := by
    unfold r
    rw [Real.log_div (exp_pos _).ne' sp.ne',log_exp]
  have coord (i : Λ) :
      u.mass i * (L (H i) + L (Y i) - log (u.mass i)) + u.mass i ≤
      2*log s * u.mass i + r (H i) * r (Y i) := by
    have e := Flow.kl_point (up i) (mul_pos (rp (H i)) (rp (Y i)))
    rw [log_mul (rp _).ne' (rp _).ne',lr,lr] at e
    linarith only [e]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => coord i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,u.sum_mass,mul_one] at h
  rw [Law.ex_eq_sum_mass]
  exact le_of_add_le_add_right (h.trans (add_le_add le_rfl pm))

end BabaiDiameter.LogLog.Gauss.Gain
