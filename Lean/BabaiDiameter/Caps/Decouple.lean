import BabaiDiameter.Caps.Adaptive

/-! Cauchy-Schwarz bounds the cost of adapting the direction to an initial block. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Real
open Design
variable {α β I : Type*} [Fintype I] {ν : Law (I → ℂ)}

theorem factor_cauchy (μ : Law α) {a b d : α → ℝ} {K : ℝ}
    (bp : ∀ x, 0 ≤ b x) (dp : ∀ x, 0 ≤ d x) (kp : 0 ≤ K)
    (le : ∀ x, a x^2 ≤ K*b x^2*d x) :
    (μ.ex a)^2 ≤ K * μ.ex b * μ.ex (fun x => b x*d x) := by
  let e := fun x => K*(b x*d x)
  have ep (x : α) : 0 ≤ e x := mul_nonneg kp (mul_nonneg (bp x) (dp x))
  have h (x : α) : |a x| ≤ √(b x) * √(e x) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,
      sq_sqrt (bp x),sq_sqrt (ep x)]
    exact (le x).trans_eq (by unfold e; ring)
  have up := pow_le_pow_left₀ (abs_nonneg _) ((μ.abs_ex_le a).trans (μ.ex_mono h)) 2
  rw [sq_abs] at up
  refine up.trans ((μ.ex_mul_sq_le _ _).trans_eq ?_)
  simp only [sq_sqrt (bp _),sq_sqrt (ep _)]
  rw [show μ.ex e = K*μ.ex (fun x => b x*d x) by unfold e; rw [Law.ex_const_mul]]
  ring

theorem decouple (μ : Law α) (ρ : Law β) (q T : α → β → ℝ) {K B : ℝ}
    (kp : 0 ≤ K) (qp : ∀ x y, 0 ≤ q x y)
    (cost : ∀ y, (μ.ex fun x => q x y ^ 2) ≤ K * (μ.ex fun x => q x y)^2)
    (fixed : ∀ z, (ρ.ex fun y => (μ.ex fun x => q x y)*T z y^2) ≤ B) :
    (μ.ex fun x => ρ.ex fun y => q x y * T x y)^2 ≤
      K * (μ.ex fun x => ρ.ex (q x)) * B := by
  let b := fun y => μ.ex fun x => q x y
  let d := fun y => μ.ex fun x => T x y^2
  have bn (y : β) : 0 ≤ b y := μ.ex_nonneg _ fun x => qp x y
  have dn (y : β) : 0 ≤ d y := μ.ex_nonneg _ fun x => sq_nonneg _
  have up (y : β) : (μ.ex fun x => q x y * T x y)^2 ≤ K * b y ^ 2 * d y :=
    (μ.ex_mul_sq_le _ _).trans (mul_le_mul_of_nonneg_right (cost y) (dn y))
  rw [Law.ex_comm,Law.ex_comm μ ρ q]
  apply (factor_cauchy ρ bn dn kp up).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg kp (ρ.ex_nonneg _ bn))
  refine le_trans (le_of_eq ?_) (μ.ex_le_const fixed)
  rw [Law.ex_comm μ ρ]
  simp only [Law.ex_const_mul,b,d]

variable (μ : Law α) (v : α → I → ℂ) (c : α → ℂ) {r k : ℕ}

noncomputable def adaptiveValue (ν : Law (I → ℂ)) (T : Tape I r → Tape I k → ℝ) :=
  (tapeLaw ν r).ex fun x => (tapeLaw ν k).ex fun y =>
    ‖polynomial μ v (extend v c x) y‖^2 * T x y

noncomputable def fixedValue (ν : Law (I → ℂ)) (r : ℕ) (T : Tape I k → ℝ) :=
  (tapeLaw ν k).ex fun y =>
    residual μ v (extend v c y) ν r * (T y)^2

theorem compare_tests (h : Design ν) (T : Tape I r → Tape I k → ℝ) {B : ℝ}
    (fixed : ∀ z, fixedValue μ v c ν r (T z) ≤ B) :
    (adaptiveValue μ v c ν T)^2 ≤ 4^r * residual μ v c ν (r+k) * B := by
  rw [residual_add]
  refine decouple (tapeLaw ν r) (tapeLaw ν k)
    (fun x y => ‖polynomial μ v (extend v c x) y‖^2) T (by positivity)
    (fun _ _ => sq_nonneg _) ?_ ?_
  · intro y
    simpa only [← pow_mul,polynomial_swap μ v c y,residual] using
      h.poly_four μ v (extend v c y) r
  · intro z
    have eq (y : Tape I k) :
        ((tapeLaw ν r).ex fun x => ‖polynomial μ v (extend v c x) y‖^2) =
          residual μ v (extend v c y) ν r :=
      Law.ex_congr _ fun x => by rw [polynomial_swap]
    simp only [eq]
    exact fixed z

end BabaiDiameter.Moments
