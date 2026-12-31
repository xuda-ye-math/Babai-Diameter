import BabaiDiameter.LogLog.QuantumCopiesFloor

/-! Cauchy–Schwarz with the squared entries of a unitary as weights.
The two marginals also control the excess due to flooring. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Replicas

variable {ι : Type} [Fintype ι] {N d : ℕ}

variable [DecidableEq ι] {X : Matrix ι ι ℂ} {a : ι → ℝ}

theorem root_factor {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (w : ℝ) :
    (|√x-√y| * w)*((√x+√y)*w) = |x-y| * w^2 := by
  have e : |√x-√y| * (√x+√y) = |x-y| := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y)),
      ← abs_mul,mul_comm,← sq_sub_sq,sq_sqrt xp,sq_sqrt yp]
  rw [← e]
  ring

theorem root_sum (hu : X ∈ unitaryGroup ι ℂ) (nn : ∀ i, 0 ≤ a i)
    (total : ∑ i, a i = 1) :
    (∑ i, ∑ j, ((√(a i)+√(a j))*‖X i j‖)^2) ≤ 4 := by
  calc
    _ ≤ 2*(∑ i, ∑ j, (a i + a j)*‖X i j‖^2) := by
      simp only [Finset.mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [mul_pow,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [sq_sqrt (nn i),sq_sqrt (nn j),sq_nonneg (√(a i)-√(a j))]
    _ = 4 := by rw [Band.charge_total hu a,total]; norm_num

theorem weighted_cauchy (hu : X ∈ unitaryGroup ι ℂ) (nn : ∀ i, 0 ≤ a i)
    (total : ∑ i, a i = 1) {c : ℝ} (cp : 0 ≤ c)
    (cs : c^2 = ∑ i, ∑ j, (√(a i)-√(a j))^2*‖X i j‖^2) :
    (∑ i, ∑ j, |a i-a j| * ‖X i j‖^2) ≤ 2*c := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun z => |√(a z.1)-√(a z.2)| * ‖X z.1 z.2‖)
    (fun z => (√(a z.1)+√(a z.2))*‖X z.1 z.2‖)
  simp only [Fintype.sum_prod_type,root_factor (nn _) (nn _)] at h
  have eq : (∑ i, ∑ j, (|√(a i)-√(a j)| * ‖X i j‖)^2) = c^2 := by
    simp only [mul_pow,sq_abs,cs]
  rw [eq] at h
  have t := h.trans (mul_le_mul_of_nonneg_left (root_sum hu nn total) (sq_nonneg c))
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [t]

theorem weights {b : ι → ℕ} {r : ℕ} (hu : X ∈ unitaryGroup ι ℂ)
    (nn : ∀ i, 0 ≤ a i) (total : ∑ i, a i = 1) (totalb : ∑ i, b i = r)
    (low : ∀ i, (b i:ℝ) ≤ N*a i) (le : N ≤ r+d)
    {c : ℝ} (cp : 0 ≤ c)
    (cs : c^2 = ∑ i, ∑ j, (√(a i)-√(a j))^2*‖X i j‖^2) :
    (∑ i, ∑ j, |(b i:ℝ)-b j| * ‖X i j‖^2) ≤ 2*d+2*(N:ℝ)*c := by
  let e (i : ι) := (N:ℝ)*a i-b i
  have fee : (∑ i, e i) ≤ d := by
    unfold e
    rw [sum_sub_distrib,← Finset.mul_sum,total,mul_one,← Nat.cast_sum,totalb]
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast le)
  have err (i j : ι) : |(b i:ℝ)-b j| ≤ e i+e j+N*|a i-a j| := by
    have f := mul_le_mul_of_nonneg_left (le_abs_self (a i-a j)) (Nat.cast_nonneg N)
    have g := mul_le_mul_of_nonneg_left (neg_le_abs (a i-a j)) (Nat.cast_nonneg N)
    unfold e
    exact abs_le.mpr ⟨by linarith only [g,low j],by linarith only [f,low i]⟩
  calc
    _ ≤ (∑ i, ∑ j, (e i+e j)*‖X i j‖^2) + (N:ℝ)*(∑ i, ∑ j, |a i-a j| * ‖X i j‖^2) := by
      simp only [Finset.mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_assoc (N:ℝ),← add_mul]
      exact mul_le_mul_of_nonneg_right (err i j) (sq_nonneg _)
    _ ≤ _ := by
      rw [Band.charge_total hu e,mul_comm 2 (N:ℝ),mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left fee (by norm_num))
        (mul_le_mul_of_nonneg_left (weighted_cauchy hu nn total cp cs) (Nat.cast_nonneg N))

end Replicas
end BabaiDiameter.LogLog.Quantum
