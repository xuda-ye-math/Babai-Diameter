import BabaiDiameter.LogLog.OrderAvailable

/-! Elementary scale bounds for a projection obtained by entropy smoothing. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Extract

variable {K F d L : ℝ} (big : 10^30 ≤ K)

include big

theorem k1 : 1 ≤ K := by linarith only [big]

theorem kp : 0 < K := zero_lt_one.trans_le (k1 big)

theorem lower {n : ℕ} (pos : 1 ≤ n) {x : ℝ} (bound : x ≤ 10^30) : x ≤ K^n :=
  (bound.trans big).trans (le_self_pow₀ (k1 big) (Nat.one_le_iff_ne_zero.mp pos))

theorem reciprocal {m n : ℕ} (le : m ≤ n) : 1/K^n ≤ 1/K^m :=
  one_div_le_one_div_of_le (pow_pos (kp big) _) (pow_le_pow_right₀ (k1 big) le)

theorem absorb {n m : ℕ} (lt : m < n) {x y : ℝ} (cap : x ≤ 10^30) (yp : 0 ≤ y) :
    x*y/K^n ≤ y/K^m := by
  have p := kp big
  rw [← Nat.sub_add_cancel lt.le, pow_add,←div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm y]
  exact mul_le_mul_of_nonneg_right (lower big (Nat.sub_pos_of_lt lt) cap) yp

theorem eps_small {ε : ℝ} (e : ε ≤ 1/K^900) : ε ≤ 1/32 :=
  e.trans (one_div_le_one_div_of_le (by norm_num) (lower big (by decide) (by norm_num)))

theorem coeff {ε : ℝ} (e : ε ≤ 1/K^900) :
    2/K^50 + (1/K^50 + 4*ε) ≤ 1/K^40 := by
  have h := e.trans (reciprocal big (show 50 ≤ 900 by decide))
  have g := absorb big (show 40 < 50 by decide) (show (7:ℝ) ≤ 10^30 by norm_num)
    zero_le_one
  simp only [div_eq_mul_inv] at h g ⊢
  linarith only [h,g]

theorem square_to_comm {x r : ℝ} (xp : 0 ≤ x) (rp : 0 ≤ r) (h : x^2 ≤ r/K^40) :
    x ≤ Real.sqrt r / K^20 := by
  have p := kp big
  rw [← sq_le_sq₀ xp (by positivity),div_pow,Real.sq_sqrt rp,←pow_mul]
  exact h

theorem ceiling {v : ℝ} (vl : 1 ≤ v) (vh : v ≤ K^250) :
    1 ≤ ⌈v⌉₊ ∧ (2*(⌈v⌉₊:ℝ)+1)*K^2 ≤ K^300 := by
  have p := kp big
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le vl)).ne',?_⟩
  have h := Nat.ceil_lt_add_one (zero_le_one.trans vl)
  have a : 2*(⌈v⌉₊:ℝ)+1 ≤ 5*K^250 := by linarith only [h,vh,vl]
  have b : 5 ≤ K^48 := lower big (by decide) (by norm_num)
  refine (mul_le_mul_of_nonneg_right a (sq_nonneg K)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ K^250)) (sq_nonneg K)).trans ?_
  rw [←pow_add,←pow_add]

end Extract
end BabaiDiameter.LogLog.Orders
