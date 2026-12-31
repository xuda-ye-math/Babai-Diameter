import BabaiDiameter.Smoothing.Regular

/-! Averaging on the left regular representation and the resolvent identity. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Window
open Matrix Finset Real
variable {G : Type} [Group G] [Fintype G]

def mix (μ : Law G) (v : G → ℝ) (x : G) : ℝ :=
  μ.ex fun g => rotateVector g v x

def smooth (σ : Law G) {a : ℝ} (ha : 1 < a) (t : ℕ) (v : G → ℝ) : G → ℝ :=
  (mix (geometric σ ha))^[t] v

omit [Fintype G] in
theorem mix_add (μ : Law G) (v w : G → ℝ) : mix μ (v+w) = mix μ v + mix μ w := by
  funext x
  exact μ.ex_add (fun g => rotateVector g v x) (fun g => rotateVector g w x)

omit [Fintype G] in
theorem mix_sub (μ : Law G) (v : G → ℝ) : mix μ v - v = bias μ v := by
  funext x
  simp only [mix, bias, increment, Pi.sub_apply, Law.ex_sub, Law.ex_const]

omit [Fintype G] in
theorem mix_convolve (μ ν : Law G) (v : G → ℝ) :
    mix (convolve μ ν) v = mix μ (mix ν v) := by
  funext x
  simp only [mix, ex_convolve, rotate_mul]
  rfl

omit [Group G] in
theorem l2_ex_le (μ : Law G) (f : G → G → ℝ) :
    l2Norm (fun x => μ.ex fun g => f g x) ^ 2 ≤ μ.ex (fun g => l2Norm (f g) ^ 2) := by
  simp only [l2Norm_sq_real, Law.ex_sum]
  exact sum_le_sum fun _ _ => μ.ex_sq_le _

theorem mix_contract (μ : Law G) (v : G → ℝ) : l2Norm (mix μ v) ≤ l2Norm v := by
  apply le_of_sq_le_sq _ (l2Norm_nonneg v)
  unfold mix
  simpa only [rotate_norm, Law.ex_const] using
    l2_ex_le μ (fun g => rotateVector g v)

variable (σ : Law G) {a : ℝ} (ha : 1 < a)

theorem mix_renewal (v : G → ℝ) :
    mix (geometric σ ha) v - v = (a-1) • bias σ (mix (geometric σ ha) v) := by
  have ap : 0 < a := zero_lt_one.trans ha
  rw [← mix_sub]
  funext x
  have e := geometric_renewal σ ha (fun g => rotateVector g v x)
  rw [rotate_one, survival] at e
  change mix (geometric σ ha) v x =
    1/a * v x + (1-1/a) * mix (convolve σ (geometric σ ha)) v x at e
  rw [mix_convolve] at e
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp at e
  linear_combination e

theorem smooth_zero (v : G → ℝ) : smooth σ ha 0 v = v := rfl

theorem smooth_succ (v : G → ℝ) (t : ℕ) :
    smooth σ ha (t+1) v = mix (geometric σ ha) (smooth σ ha t v) :=
  Function.iterate_succ_apply' _ _ _

theorem smooth_add (v w : G → ℝ) (t : ℕ) :
    smooth σ ha t (v+w) = smooth σ ha t v + smooth σ ha t w := by
  induction t with
  | zero => rfl
  | succ t ih => rw [smooth_succ, ih, mix_add, smooth_succ, smooth_succ]

theorem smooth_contract (v : G → ℝ) (t : ℕ) :
    l2Norm (smooth σ ha t v) ≤ l2Norm v := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [smooth_succ]
    exact (mix_contract _ _).trans ih

end BabaiDiameter.LogLog.Window
