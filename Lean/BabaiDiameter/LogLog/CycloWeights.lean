import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The interpolation weights for the positive square nodes.
The factorial ratio is at most two, uniformly in the number of nodes. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Finset
variable {D j : ℕ}

def remaining (D j : ℕ) : Finset ℕ := (Ico 1 (D+1)).erase j
def gap (j l : ℕ) : ℕ := (j-l)+(l-j)

theorem gap_product (hj : 1 ≤ j) (top : j ≤ D) :
    (∏ l ∈ remaining D j, gap j l) = (j-1).factorial * (D-j).factorial := by
  have sep : remaining D j = Ico 1 j ∪ Ico (j+1) (D+1) := by
    ext l
    simp only [remaining,mem_erase,mem_Ico,mem_union]
    omega
  have dj : Disjoint (Ico 1 j) (Ico (j+1) (D+1)) := by
    rw [disjoint_left]
    intro l hl hr
    rw [mem_Ico] at hl hr
    omega
  rw [sep,prod_union dj]
  congr 1
  · have eq : (∏ l ∈ Ico 1 j, gap j l) = ∏ l ∈ Ico 1 j, (j-l) := by
      apply prod_congr rfl
      intro l hl
      rw [mem_Ico] at hl
      unfold gap
      omega
    rw [eq]
    simpa only [id_eq,show j+1-j = 1 by omega,show j+1-1=(j-1)+1 by omega,prod_Ico_id_eq_factorial]
      using prod_Ico_reflect id 1 (m:=j) (n:=j) (by omega)
  · rw [prod_Ico_eq_prod_range,Nat.add_sub_add_right, Nat.factorial_eq_prod_range_add_one]
    apply prod_congr rfl
    intro l _
    unfold gap
    omega

theorem plus_product (D j : ℕ) :
    j.factorial * (∏ l ∈ Ico 1 (D+1), (j+l)) = (j+D).factorial := by
  rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel,← Nat.factorial_mul_ascFactorial,
    Nat.ascFactorial_eq_prod_range]
  simp only [add_assoc]

theorem denominator (hj : 1 ≤ j) (top : j ≤ D) :
    2*j^2 * (∏ l ∈ remaining D j, gap j l * (j+l)) = (j+D).factorial * (D-j).factorial := by
  have fac : j.factorial = j*(j-1).factorial := by
    simpa only [Nat.sub_add_cancel hj] using Nat.factorial_succ (j-1)
  have mid := mul_prod_erase (Ico 1 (D+1)) (fun l => j + l) (a:=j) (mem_Ico.mpr ⟨hj,Nat.lt_succ_of_le top⟩)
  rw [prod_mul_distrib,gap_product hj top,← plus_product,← mid,fac]
  unfold remaining
  ring

theorem factorial_ratio (top : j ≤ D) : D.factorial^2 ≤ (j+D).factorial * (D-j).factorial := by
  have a := Nat.factorial_mul_ascFactorial (D-j) j
  rw [Nat.sub_add_cancel top] at a
  rw [sq,Nat.add_comm j D,← Nat.factorial_mul_ascFactorial]
  have b := Nat.ascFactorial_le j (show D-j+1 ≤ D+1 by omega)
  calc
    _ = D.factorial * ((D-j).factorial * (D-j+1).ascFactorial j) := by rw [a]
    _ ≤ D.factorial * ((D-j).factorial * (D+1).ascFactorial j) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)
    _ = _ := by ring

theorem square_product (hj : 1 ≤ j) (top : j ≤ D) :
    (∏ l ∈ remaining D j, l^2) ≤ 2 * (∏ l ∈ remaining D j, gap j l * (j+l)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j^2 by positivity)
  rw [← mul_assoc,mul_comm (j^2) 2,denominator hj top]
  have eq := mul_prod_erase (Ico 1 (D+1)) (fun l : ℕ => l^2) (a:=j) (mem_Ico.mpr ⟨hj,Nat.lt_succ_of_le top⟩)
  unfold remaining
  rw [eq,prod_pow,prod_Ico_id_eq_factorial]
  exact factorial_ratio top

theorem cast_gap (j l : ℕ) :
    ((gap j l * (j+l) : ℕ) : ℝ) = |(j:ℝ)^2-(l:ℝ)^2| := by
  rw [Nat.cast_mul,Nat.cast_add,sq_sub_sq,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+l)]
  unfold gap
  rcases le_total l j with h | h
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),mul_comm]
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),neg_sub,mul_comm]

theorem weights (hj : 1 ≤ j) (top : j ≤ D) :
    (∏ l ∈ remaining D j, (l:ℝ)^2 / |(j:ℝ)^2-(l:ℝ)^2|) ≤ 2 := by
  have pos : 0 < ∏ l ∈ remaining D j, |(j:ℝ)^2-(l:ℝ)^2| := by
    apply prod_pos
    intro l hl
    have ne := (mem_erase.mp hl).1
    rw [← cast_gap,Nat.cast_pos]
    have : 0 < gap j l := by unfold gap; omega
    exact Nat.mul_pos this (by omega)
  rw [prod_div_distrib,div_le_iff₀ pos]
  simp_rw [← cast_gap]
  exact_mod_cast square_product hj top

end BabaiDiameter.LogLog.Cyclo
