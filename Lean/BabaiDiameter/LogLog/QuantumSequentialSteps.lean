import BabaiDiameter.LogLog.QuantumSequentialWalk

/-! Two one-step bounds. The earlier state is independent of the new
sample. In the other bound the observable is fixed while averaging the
independent measurement prepended to the history. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I Z : Type} [Fintype I] [DecidableEq I] {μ : Law Z}
  {A T : Z → Matrix I I ℂ} {P ξ t : ℝ}

def hit (μ : Law Z) (A T : Z → Matrix I I ℂ) (H : Matrix I I ℂ) :=
  μ.ex (fun y => score (A y) (T y) H)

theorem hit_one (μ : Law Z) (A T : Z → Matrix I I ℂ) :
    hit μ A T 1 = μ.ex (fun y => (A y * T y).trace.re) := by
  simp only [hit,score,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

structure Control (μ : Law Z) (A T : Z → Matrix I I ℂ) (P ξ : ℝ) : Prop where
  sa : ∀ z ∈ μ.support, (A z).IsHermitian ∧ (A z).opNorm ≤ 1
  st : ∀ z ∈ μ.support, (T z).IsHermitian ∧ (T z).opNorm ≤ 1
  pp : 1 ≤ P
  small : 2*(Fintype.card I:ℝ) ≤ P
  weak : ∀ θ : Matrix I I ℂ, State θ → μ.ex (fun z => ‖(θ*T z).trace‖) ≤ ξ
  comm : ∀ y ∈ μ.support, μ.ex (fun z => (A z*T y - T y*A z).opNorm) ≤ 1/P^4

namespace Control

variable (c : Control μ A T P ξ)
include c

theorem right_step :
    hit μ A T - (1/P) • mass ≤ right μ A (hit μ A T) := by
  intro H
  have h := μ.ex_mono_support fun y hy => expected_loss c.sa c.pp c.small c.comm H y hy
  rw [Law.ex_sub,Law.ex_const,Law.ex_comm] at h
  simp only [Pi.sub_apply,hit,right,Pi.smul_apply,smul_eq_mul,← Law.ex_add]
  exact h

omit [DecidableEq I] in
theorem old_score (H : Matrix I I ℂ) :
    mass H * μ.ex (fun z => ‖(normalized (gram H) * T z).trace‖) ≤ ξ * mass H := by
  rw [mul_comm ξ]
  rcases (mass_nonneg H).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (c.weak _ (normalized_state (gram_pos H) h)) h.le

theorem left_step (ht : 0 ≤ t) :
    (2*t) • (hit μ A T - ξ • mass) ≤
      (2:ℝ) • (potential - left μ A potential) + (t^2) • mass := by
  intro H
  have h := μ.ex_mono_support fun z hz => split (c.sa z hz) (c.st z hz) H ht
  rw [Law.ex_const_mul,Law.ex_sub,Law.ex_const_mul,Law.ex_add,Law.ex_const_mul,
    Law.ex_sub,Law.ex_const,Law.ex_const] at h
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hit,left]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (c.old_score H) _)
    (mul_nonneg (by norm_num) ht)).trans h

theorem right_bound (n : ℕ) :
    hit μ A T 1 - (n:ℝ)*((1/P)*Fintype.card I) ≤ walk μ A n (hit μ A T) := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,sub_zero,walk_zero,le_refl]
  | succ n ih =>
    have h := walk_mono μ A n c.right_step
    rw [walk_sub,walk_smul,walk_mass μ A c.sa,← walk_right] at h
    rw [Nat.cast_succ]
    linarith only [ih,h]

theorem left_bound (ht : 0 ≤ t) (n : ℕ) :
    2*t*(walk μ A n (hit μ A T) - ξ * Fintype.card I) ≤
      2*(walk μ A n potential - walk μ A (n+1) potential) + t^2 * Fintype.card I := by
  have h := walk_mono μ A n (c.left_step ht)
  rwa [walk_smul,walk_sub,walk_smul,walk_add,walk_smul,walk_sub,walk_smul,
    walk_mass μ A c.sa,← walk_left] at h

end Control
end Sequential
end BabaiDiameter.LogLog.Quantum
