import BabaiDiameter.Caps.Fixed

/-! Logarithmic comparison of the adaptive and fixed tests. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)}
  {μ : Law α} {v : α → I → ℂ} {r k n : ℕ} {δ τ η E t : ℝ}

theorem cap_constraint (h : Design ν) {w₀ : I → ℂ} (hw₀ : l2Norm w₀ = 1)
    (cmp : Comparable μ v n t E) (eq : n = r+(k+1)) (tp : 0 ≤ τ) (ts : τ ≤ 1)
    (dp : 0 < δ) (hs : η ≤ 1)
    (near : (4-δ)*level μ v (fun _ => 1) ν 2 r (k+1) <
      level μ v (fun _ => 1) ν 2 (r+1) k)
    (rare : ∀ w : I → ℂ, l2Norm w = 1 →
      μ.pr (fun i => (1-η)*t < ‖ip (v i) w‖^2) ≤ exp (-(2*n))) :
    ((k+1:ℕ):ℝ)*τ*(η-δ-6*τ) ≤ 7 + 14*r + 9*E := by
  have p := cmp.pos
  have up := adaptive_constraint h hw₀ cmp eq tp dp near (fun w hw =>
    fixed_upper h cmp eq hw hs tp ts (rare w hw))
  have a := power_estimate (by norm_num : (0:ℝ) ≤ 4) 2 (by norm_num) r
  have b := power_estimate (by norm_num : (0:ℝ) ≤ 6) 3 (by norm_num) 1
  norm_num at a b
  let l := ((k+1:ℕ):ℝ)*τ*(2-δ-6*τ)
  let u := 2*(2+6*r+4*E) + 2*r + 3 + ((k+1:ℕ):ℝ)*((2-η)*τ)
  have lo : exp (l-E) * t^(2*n) ≤ gain τ δ (k+1)^2 * correlation μ v (2*n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left cmp.lower (sq_nonneg _))
    unfold l gain
    rw [sq,← exp_add,add_halves,← mul_assoc ((k+1:ℕ):ℝ),sub_eq_add_neg,exp_add,mul_assoc (exp _)]
  have hi : exp (l-E) * t^(2*n) ≤ exp u * t^(2*n) := by
    apply (lo.trans up).trans
    have one := mul_le_mul_of_nonneg_left a (sq_nonneg (exp (2+6*r+4*E)))
    have two := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right b (exp_pos (((k+1:ℕ):ℝ)*((2-η)*τ))).le)
      (pow_nonneg p.le (2*n))
    apply (mul_le_mul one two (by positivity) (by positivity)).trans_eq
    unfold u
    simp only [sq,two_mul,exp_add]
    ring
  have cmp' := exp_le_exp.mp (le_of_mul_le_mul_right hi (pow_pos p _))
  unfold l u at cmp'
  linarith only [cmp']

end BabaiDiameter.Moments
