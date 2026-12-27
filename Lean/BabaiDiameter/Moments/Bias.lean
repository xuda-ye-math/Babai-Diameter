import BabaiDiameter.Moments.Early

/-! Passing from the second-moment bias to the ordinary bias of a good prefix. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α : Type*} {δ : ℝ}

theorem hot_mass (μ : Law α) (q b : α → ℝ) (qp : ∀ a, 0 ≤ q a)
    (dp : 0 < δ) (step : ∀ a, b a ≤ 4*q a^2)
    (near : (4-δ)*(μ.ex fun a => q a^2) < μ.ex b) :
    (μ.ex fun a => q a^2)^2 ≤ 4 * (μ.ex fun a => q a^3) *
      (μ.ex fun a => if (4-2*δ)*q a^2 < b a then q a else 0) := by
  let u := fun a => q a * √(q a)
  let w := fun a => if (4-2*δ)*q a^2 < b a then √(q a) else 0
  have le (a : α) : b a ≤ (4-2*δ)*q a^2 + 2*δ*(u a*w a) := by
    unfold u w
    split
    · rw [mul_assoc (q a),mul_self_sqrt (qp a)]
      linarith only [step a]
    · next h => simpa only [mul_zero,add_zero] using le_of_not_gt h
  have s := μ.ex_mono le
  rw [Law.ex_add,Law.ex_const_mul,Law.ex_const_mul] at s
  have l : (μ.ex fun a => q a^2) ≤ 2 * (μ.ex fun a => u a*w a) := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [s,near]
  have up := μ.ex_mul_sq_le u w
  have eu (a : α) : u a ^ 2 = q a^3 := by
    rw [show u a = q a * √(q a) by rfl,mul_pow,sq_sqrt (qp a),pow_succ (q a) 2]
  have ew (a : α) : w a ^ 2 = if (4-2*δ)*q a^2 < b a then q a else 0 := by
    unfold w
    split <;> simp [sq_sqrt (qp a)]
  simp only [eu,ew] at up
  linarith only [up,pow_le_pow_left₀ (μ.ex_nonneg _ fun _ => sq_nonneg _) l 2]

variable {I : Type*} [Fintype I] {ν : Law (I → ℂ)} (μ : Law α) (v : α → I → ℂ)
  (c : α → ℂ) {r k n : ℕ} {E t : ℝ}

noncomputable def burst (ν : Law (I → ℂ)) (k : ℕ) :=
  (ν.prod ν).ex fun s => residual μ v (update v c s) ν k ^ 2

def Hot (ν : Law (I → ℂ)) (k : ℕ) (δ : ℝ) :=
  (4-2*δ)*residual μ v c ν (k+1)^2 < burst μ v c ν k

noncomputable instance hotDecidable (ν : Law (I → ℂ)) (k : ℕ) (δ : ℝ) :
    Decidable (Hot μ v c ν k δ) := by unfold Hot; infer_instance

noncomputable def retained (ν : Law (I → ℂ)) (r k : ℕ) (δ : ℝ) :=
  (tapeLaw ν r).ex fun x => if Hot μ v (extend v c x) ν k δ then
    residual μ v (extend v c x) ν (k+1) else 0

theorem retained_nn (ν : Law (I → ℂ)) (r k : ℕ) (δ : ℝ) :
    0 ≤ retained μ v c ν r k δ := by
  apply Law.ex_nonneg
  intro x
  split
  · exact residual_nn _ _ _ _ _
  · exact le_rfl

theorem retained_mass (h : Design ν) (dp : 0 < δ)
    (near : (4-δ)*level μ v c ν 2 r (k+1) < level μ v c ν 2 (r+1) k) :
    level μ v c ν 2 r (k+1)^2 ≤ 4 * level μ v c ν 3 r (k+1) * retained μ v c ν r k δ := by
  rw [level_step] at near
  exact hot_mass (tapeLaw ν r) (fun x => residual μ v (extend v c x) ν (k+1))
    (fun x => burst μ v (extend v c x) ν k) (fun _ => residual_nn _ _ _ _ _)
    dp (fun _ => h.step_four _ _ _ _) near

end BabaiDiameter.Moments
