import BabaiDiameter.TransferCost.Counting
import BabaiDiameter.Reduction.Smaller

/-! The spare powers of the scale in the long model. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

open Real (exp)
attribute [local irreducible] Length.stretch

variable [Fintype G] {v : G → ℝ}

noncomputable def shortRadius (k X : ℝ) (S : Finset G) (j : ℝ) :=
  budgetRadius k X S * exp (-(j*(k*log X)))

omit [Group G] [Fintype G] in
theorem nn (k X : ℝ) (S : Finset G) (j : ℝ) : 0 ≤ shortRadius k X S j := by
  unfold shortRadius budgetRadius
  positivity

variable (h : Critical k X S v)
include h

theorem exchange {j m : ℝ} {n : ℕ} (l : m+n ≤ j) :
    shortRadius k X S j * radiusScale k X ^ n ≤ shortRadius k X S m := by
  rw [shortRadius,shortRadius,radiusScale,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold budgetRadius; positivity)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right l h.scale_pos.le]

theorem long_fit :
    shortRadius k X S 1500 * Length.stretch X^300 ≤ longRadius k X S := by
  have l := Length.room h.regime (by decide : 300 ≤ 10^10)
  exact (mul_le_mul_of_nonneg_left l (nn _ _ _ _)).trans
    (by simpa only [pow_one] using! exchange h (n:=1) (m:=1000) (j:=1500) (by norm_num))

theorem spare [Nontrivial G] : radiusScale k X^31 ≤ shortRadius k X S 1900 := by
  rw [shortRadius,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ h.budget_floor
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),radiusScale,← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [Real.log_two_lt_d9,h.scale_large]

theorem poly_fit (p : Params.{u} C X L) (l : L^6 ≤ radiusScale k X)
    (sn : 0 ≤ s) (sr : s ≤ radiusScale k X^30) {n : ℕ} (n6 : n ≤ 6) :
    L^n*s ≤ radiusScale k X^31 := by
  rw [pow_succ' (radiusScale k X) 30]
  exact mul_le_mul ((pow_le_pow_right₀ p.one n6).trans l) sr sn (zero_le_one.trans h.radius_exceeds.le)

theorem isolate_fit (p : Params.{u} C X L) (l : L^6 ≤ radiusScale k X) :
    20000*X^6*shortRadius k X S 1900 ≤ shortRadius k X S 1500 := by
  rw [mul_comm]
  have k := p.overhead.trans ((le_self_pow₀ p.one (by decide : (6:ℕ) ≠ 0)).trans l)
  apply (mul_le_mul_of_nonneg_left k (nn _ _ _ _)).trans
  simpa only [pow_one] using exchange h (n:=1) (m:=1500) (j:=1900) (by norm_num)

end BabaiDiameter.TransferCost
