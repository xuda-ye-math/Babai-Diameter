import BabaiDiameter.LogLog.PackingHitVariance

/-! A quadratic bound for the contribution of unpredictable trajectories on exceptional samples. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {I X Ω : Type} {d θ α : ℝ}

private theorem abnormal (σ : Law Ω) (Z : Ω → ℝ) (Bad : Ω → Prop) (dp : 0 < d)
    (mean : σ.ex Z ≤ d) (variance : σ.ex (fun s => Z s ^ 2) ≤ (σ.ex Z)^2 + 3*α) :
    σ.ex (fun s => if Bad s then Z s else 0) ≤ 2*d * σ.pr Bad + 3*α/d := by
  let m := σ.ex Z
  have point (s : Ω) : d * (if Bad s then Z s else 0) ≤
      Z s ^ 2 - 2*m*Z s + m^2 + 2*d^2 * (if Bad s then 1 else 0) := by
    by_cases h : Bad s
    · simp only [h,↓reduceIte]
      have aux : d*m ≤ d*d := mul_le_mul_of_nonneg_left mean dp.le
      linarith only [aux,sq_nonneg (Z s - m - d/2),sq_nonneg d]
    · simp only [h,↓reduceIte,mul_zero,add_zero]
      linarith only [sq_nonneg (Z s - m)]
  apply le_of_mul_le_mul_left _ dp
  rw [mul_add,mul_div_cancel₀ _ dp.ne']
  have e := σ.ex_mono point
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_add,Law.ex_sub,Law.ex_const_mul,
    Law.ex_const,Law.ex_const_mul] at e
  rw [Law.pr_eq]
  dsimp only [m] at e
  linarith only [e,variance]

variable [Fintype I]

theorem light_hits (pos : 0 < θ) (le : θ ≤ 1) {ρ : Law X} {F : X → Prop}
    {t : X → Triple I} (sp : sparse ρ F t α) (Bad : Sets I → Prop) (E : X → Prop) :
    θ^3 * ρ.pr E ≤ θ^3 * ρ.pr (fun x => ¬ F x) +
    (trials I θ).ex (fun S => ρ.pr (fun x => ¬ Bad S ∧ accept S (t x) ∧ E x)) +
    2*θ^3 * (trials I θ).pr Bad + 3*α/θ^3 := by
  let Z (S : Sets I) := ρ.pr (fun x => F x ∧ accept S (t x))
  have dp := pow_pos pos 3
  have mean : (trials I θ).ex Z ≤ θ^3 := by
    rw [show Z = _ from rfl,first_moment pos.le le]
    exact mul_le_of_le_one_right dp.le (Law.pr_le_one _ _)
  have ab := abnormal (trials I θ) Z Bad dp mean (variance pos.le le sp)
  have union : ρ.pr E ≤ ρ.pr (fun x => ¬ F x) + ρ.pr (fun x => F x ∧ E x) :=
    Law.pr_le_add _ (by intro x; tauto)
  let U (S : Sets I) := ρ.pr (fun x => ¬ Bad S ∧ accept S (t x) ∧ E x)
  have reg : θ^3 * ρ.pr (fun x => F x ∧ E x) ≤
      (trials I θ).ex U + (trials I θ).ex (fun s => if Bad s then Z s else 0) := by
    rw [← first_moment pos.le le _ _ t,← Law.ex_add]
    apply Law.ex_mono
    intro S
    by_cases hb : Bad S
    · simp only [hb,↓reduceIte]
      exact (ρ.pr_mono (fun _ h => ⟨h.1.1,h.2⟩ : ∀ x, (F x ∧ E x) ∧ accept S (t x) →
        F x ∧ accept S (t x))).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
    · simp only [hb,↓reduceIte,add_zero]
      exact ρ.pr_mono (fun _ h => ⟨hb,h.2,h.1.2⟩)
  dsimp only [U] at reg
  linarith only [mul_le_mul_of_nonneg_left union dp.le,ab,reg]

end BabaiDiameter.LogLog.Packing.Hit
