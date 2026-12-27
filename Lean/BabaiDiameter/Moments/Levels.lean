import BabaiDiameter.Moments.Residual

/-! Explicit fourth and sixth moments at every prefix length. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {I α : Type*} [Fintype I] {ν : Law (I → ℂ)} (μ : Law α) (v : α → I → ℂ)
  (c : α → ℂ)

noncomputable def level (ν : Law (I → ℂ)) (p r k : ℕ) :=
  (tapeLaw ν r).ex fun x => residual μ v (extend v c x) ν k ^ p

theorem level_nonneg (ν : Law (I → ℂ)) (p r k : ℕ) : 0 ≤ level μ v c ν p r k :=
  Law.ex_nonneg _ _ fun _ => pow_nonneg (residual_nn _ _ _ _ _) _

theorem level_first (ν : Law (I → ℂ)) (p n : ℕ) :
    level μ v c ν p 0 n = residual μ v c ν n ^ p := by
  simp only [level,extend_zero,Law.ex_const]

theorem level_last (ν : Law (I → ℂ)) (p n : ℕ) :
    level μ v c ν p n 0 = (tapeLaw ν n).ex fun x => ‖polynomial μ v c x‖^(2*p) := by
  simp only [level,residual_last,pow_mul]

theorem level_step (ν : Law (I → ℂ)) (p r k : ℕ) :
    level μ v c ν p (r+1) k = (tapeLaw ν r).ex fun x =>
      (ν.prod ν).ex fun s => residual μ v (update v (extend v c x) s) ν k ^ p := by
  unfold level tapeLaw
  rw [Radial.ex_snoc]
  simp only [extend_snoc]

namespace Design
variable (h : Design ν)
include h

theorem next_four (r k : ℕ) :
    level μ v c ν 2 (r+1) k ≤ 4*level μ v c ν 2 r (k+1) := by
  rw [level_step,level,← Law.ex_const_mul]
  exact Law.ex_mono _ fun _ => h.step_four _ _ _ _

theorem next_six (r k : ℕ) :
    level μ v c ν 3 (r+1) k ≤ 36*level μ v c ν 3 r (k+1) := by
  rw [level_step,level,← Law.ex_const_mul]
  exact Law.ex_mono _ fun _ => h.step_six _ _ _ _

theorem level_four (r k : ℕ) :
    level μ v c ν 2 r k ≤ 4^r * residual μ v c ν (r+k)^2 := by
  induction r generalizing k with
  | zero => simp only [level_first,zero_add,pow_zero,one_mul,le_refl]
  | succ r ih =>
    apply (h.next_four μ v c r k).trans
    rw [show r+1+k=r+(k+1) by omega,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

theorem level_six (r k : ℕ) :
    level μ v c ν 3 r k ≤ 36^r * residual μ v c ν (r+k)^3 := by
  induction r generalizing k with
  | zero => simp only [level_first,zero_add,pow_zero,one_mul,le_refl]
  | succ r ih =>
    apply (h.next_six μ v c r k).trans
    rw [show r+1+k=r+(k+1) by omega,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

theorem poly_four (n : ℕ) :
    ((tapeLaw ν n).ex fun x => ‖polynomial μ v c x‖^4) ≤ 4^n * residual μ v c ν n^2 := by
  simpa only [level_last,add_zero] using h.level_four μ v c n 0

theorem level_finish (r k : ℕ) :
    level μ v c ν 2 (r+k) 0 ≤ 4^k * level μ v c ν 2 r k := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [show r+(k+1)=r+1+k by omega]
    apply le_trans (ih (r+1))
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.next_four μ v c r k) (by positivity)

theorem level_lower (r k : ℕ) :
    4^r * correlation μ v (2*(r+k))^4 ≤
      correlation μ v (4*(r+k))*level μ v (fun _ => 1) ν 2 r k := by
  have le := h.level_finish μ v (fun _ => 1) r k
  rw [level_last] at le
  simp only [plain_eq] at le
  have h1 := h.fourth_lower μ v (r+k)
  rw [pow_add] at h1
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^k)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left le (correlation_nonneg _ _ _))
  linarith only [h2]

end Design
end BabaiDiameter.Moments
