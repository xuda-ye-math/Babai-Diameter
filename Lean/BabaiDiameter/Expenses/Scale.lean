import BabaiDiameter.Packing.Threshold

/-! Converting a lower displacement estimate to a two-logarithm saving. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}

structure Budget (R t D : ℝ) : Prop where
  nn : 0 ≤ R
  one : 1 ≤ D
  eq : t = log (2*D)
  small : R * t^2 ≤ 1408*D

theorem half (dp : 1 ≤ D) : 1/2 ≤ log (2*D) :=
  Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) (by linarith))

theorem budget (dp : 1 ≤ D) (nn : 0 ≤ R)
    (a : R * max 2 (Motion.kappa D) ≤ 704*D*log (2*D)^2) : Budget R (log (2*D)) D := by
  have one := half dp
  have p : 0 < log (2*D) := by linarith only [one]
  refine ⟨nn,dp,rfl,?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  have c : log (2*D)^5 ≤ max 2 (Motion.kappa D) :=
    (le_max_right (1:ℝ) _).trans (le_max_right _ _)
  linarith only [a,mul_le_mul_of_nonneg_left c nn,
    mul_le_mul_of_nonneg_left one (show 0 ≤ R*log (2*D)^4 by positivity)]

namespace Budget
variable (p : Budget R t D)
include p

theorem low : 1/2 ≤ t := p.eq.symm ▸ half p.one

theorem size : R ≤ 5632*D := by
  have s : 1/4 ≤ t^2 := by nlinarith only [p.low]
  linarith only [p.small,mul_le_mul_of_nonneg_left s p.nn]

theorem logarithm : log (10*R+1) ≤ 10^6*t^2 := by
  have nn := p.nn
  have le : 10*R+1 ≤ 60000*(2*D) := by linarith only [p.size,p.one]
  have k := log_le_log (by positivity) le
  rw [log_mul (by norm_num) (by linarith only [p.one]),← p.eq] at k
  nlinarith only [k,p.low,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 60000)]

end Budget

end BabaiDiameter.Expenses
