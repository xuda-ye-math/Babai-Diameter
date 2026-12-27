import BabaiDiameter.Caps.Decouple

/-! A direction chosen from the prefix and a universal fixed-test lower bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
open Design
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)}
  {μ : Law α} {v : α → I → ℂ} {r k n : ℕ} {δ τ E t B : ℝ}

theorem choose_tests (h : Design ν) {w₀ : I → ℂ} (hw₀ : l2Norm w₀ = 1)
    (μ : Law α) (v : α → I → ℂ) (c : α → ℂ) (r k : ℕ) (tp : 0 ≤ τ) (δ : ℝ) :
    ∃ w : Tape I r → I → ℂ, (∀ x, l2Norm (w x) = 1) ∧
      gain τ δ (k+1) * retained μ v c ν r k δ ≤
        adaptiveValue μ v c ν (fun x => test (w x) τ (n:=k+1)) := by
  have one (x : Tape I r) : ∃ w : I → ℂ, l2Norm w = 1 ∧
      gain τ δ (k+1) * (if Hot μ v (extend v c x) ν k δ then
        residual μ v (extend v c x) ν (k+1) else 0) ≤
        (tapeLaw ν (k+1)).ex (fun y => ‖polynomial μ v (extend v c x) y‖^2 * test w τ y) := by
    split
    · next hot => exact adaptive μ v _ h tp hot
    · rw [mul_zero]
      exact ⟨w₀,hw₀,Law.ex_nonneg _ _ fun _ =>
        mul_nonneg (sq_nonneg _) (test_pos _ _ _).le⟩
  choose w hw le using one
  refine ⟨w,hw,?_⟩
  unfold retained
  rw [← Law.ex_const_mul]
  exact Law.ex_mono _ le

theorem adaptive_constraint (h : Design ν) {w₀ : I → ℂ} (hw₀ : l2Norm w₀ = 1)
    (cmp : Comparable μ v n t E) (eq : n = r+(k+1)) (tp : 0 ≤ τ) (dp : 0 < δ)
    (near : (4-δ)*level μ v (fun _ => 1) ν 2 r (k+1) <
      level μ v (fun _ => 1) ν 2 (r+1) k)
    (fixed : ∀ w : I → ℂ, l2Norm w = 1 →
      fixedValue μ v (fun _ => 1) ν r (test w τ (n:=k+1)) ≤ B) :
    gain τ δ (k+1)^2 * correlation μ v (2*n) ≤
      exp (2+6*r+4*E)^2 * 4^r * B := by
  obtain ⟨w,hw,lower⟩ := choose_tests h hw₀ μ v (fun _ => 1) r k tp δ
  have upper := compare_tests μ v (fun _ => 1) h (fun x => test (w x) τ (n:=k+1))
    (fun x => fixed _ (hw x))
  unfold residual at upper
  simp only [plain_eq,h.plain_second,← eq] at upper
  have mass := retained_bound h cmp eq dp near
  have gp : 0 < gain τ δ (k+1) := exp_pos _
  have pp := cmp.positive
  have lb := mul_le_mul_of_nonneg_left mass gp.le
  rw [mul_left_comm] at lb
  have l := (pow_le_pow_left₀ (mul_pos gp pp).le
    (lb.trans (mul_le_mul_of_nonneg_left lower (exp_pos _).le)) 2)
  rw [mul_pow,mul_pow] at l
  apply le_of_mul_le_mul_right _ pp
  linarith only [l,mul_le_mul_of_nonneg_left upper (sq_nonneg (exp (2+6*r+4*E)))]

end BabaiDiameter.Moments
