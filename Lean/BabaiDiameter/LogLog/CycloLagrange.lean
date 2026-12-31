import BabaiDiameter.LogLog.CycloWeights
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Control variation near an endpoint of a progression by interpolation at
its square indices. The increment may have either sign. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset Real

def node (c a : ℂ) (j : ℕ) : ℂ := c + a * (j:ℂ)^2

variable {D j l : ℕ} {a c t : ℂ} {B : ℝ}

theorem node_zero (c a : ℂ) : node c a 0 = c := by simp [node]

theorem node_distance (c a : ℂ) (j l : ℕ) :
    ‖node c a j - node c a l‖ = ‖a‖ * |(j:ℝ)^2 - (l:ℝ)^2| := by
  have eq : ((j:ℂ)^2 - (l:ℂ)^2) = (((j:ℝ)^2 - (l:ℝ)^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [node,node,add_sub_add_left_eq_sub,← mul_sub,eq,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem node_injective (c : ℂ) (ha : 0 < ‖a‖) : Function.Injective (node c a) := by
  intro j l h
  have e : ‖node c a j - node c a l‖ = 0 := by rw [h,sub_self,norm_zero]
  rw [node_distance,mul_eq_zero,or_iff_right ha.ne',abs_eq_zero,sub_eq_zero] at e
  have nat : j^2 = l^2 := by exact_mod_cast e
  nlinarith

theorem basis_norm (x y t : ℂ) :
    ‖(Lagrange.basisDivisor x y).eval t‖ = ‖t-y‖ / ‖x-y‖ := by
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,norm_inv,
    inv_mul_eq_div]

theorem first_factor (ha : 0 < ‖a‖) (hj : 1 ≤ j) (close : ‖t-c‖ ≤ B) :
    ‖(Lagrange.basisDivisor (node c a j) (node c a 0)).eval t‖ ≤ B / ‖a‖ := by
  rw [basis_norm,node_distance,node_zero,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,abs_of_nonneg (sq_nonneg _)]
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have lo := le_mul_of_one_le_right ha.le (one_le_pow₀ (n:=2) j1)
  exact (div_le_div_of_nonneg_left (norm_nonneg _) ha lo).trans
    (div_le_div_of_nonneg_right close ha.le)

theorem other_factor (ha : 0 < ‖a‖) (hl : 1 ≤ l) (j : ℕ) (close : ‖t-c‖ ≤ B) :
    ‖(Lagrange.basisDivisor (node c a j) (node c a l)).eval t‖ ≤
    (B / ‖a‖ + 1) * ((l:ℝ)^2 / |(j:ℝ)^2 - (l:ℝ)^2|) := by
  have c0 : 0 ≤ B := (norm_nonneg _).trans close
  have dist : ‖node c a l - c‖ = ‖a‖ * (l:ℝ)^2 := by
    rw [node,add_sub_cancel_left,norm_mul,norm_pow,Complex.norm_natCast]
  have val : ‖t - node c a l‖ ≤ (B+‖a‖) * (l:ℝ)^2 := by
    have l1 : 1 ≤ (l:ℝ) := by exact_mod_cast hl
    have tr := norm_sub_le (t-c) (node c a l-c)
    rw [sub_sub_sub_cancel_right,dist] at tr
    linarith only [close,tr,le_mul_of_one_le_right c0 (one_le_pow₀ (n:=2) l1)]
  rw [basis_norm,node_distance]
  apply (div_le_div_of_nonneg_right val (mul_nonneg ha.le (abs_nonneg _))).trans
  rw [← div_mul_div_comm,add_div,div_self ha.ne']

theorem weight_budget (h : (D:ℝ) * (B / ‖a‖) ≤ 1) (nb : 0 ≤ B) (j : ℕ) :
    (B / ‖a‖ + 1) ^ (remaining D j).card ≤ 3 := by
  have b := div_nonneg nb (norm_nonneg a)
  have card : (remaining D j).card ≤ D := card_erase_le.trans (by rw [Nat.card_Ico,Nat.add_sub_cancel])
  apply (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans
  rw [← exp_nat_mul]
  refine le_trans (exp_le_exp.mpr ?_) exp_one_lt_three.le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) b).trans h

theorem lagrange_bound (ha : 0 < ‖a‖) (hj : 1 ≤ j) (top : j ≤ D)
    (h : (D:ℝ) * (B / ‖a‖) ≤ 1) (close : ‖t-c‖ ≤ B) :
    ‖(Lagrange.basis (range (D+1)) (node c a) j).eval t‖ ≤ B/‖a‖ * 6 := by
  have nb := (norm_nonneg _).trans close
  have dis : (range (D+1)).erase j = insert 0 (remaining D j) := by
    ext l
    simp only [mem_erase,mem_range,mem_insert,remaining,mem_Ico]
    omega
  have zero : 0 ∉ remaining D j := by simp [remaining]
  rw [Lagrange.basis,dis,prod_insert zero,eval_mul,norm_mul,eval_prod,norm_prod]
  apply mul_le_mul (first_factor ha hj close) _ (by positivity) (by positivity)
  have v := prod_le_prod₀ (s:=remaining D j) (fun l _ =>
    norm_nonneg ((Lagrange.basisDivisor (node c a j) (node c a l)).eval t))
    (fun l hl => other_factor ha (mem_Ico.mp (mem_erase.mp hl).2).1 j close)
  rw [prod_mul_distrib,prod_const] at v
  refine v.trans ((mul_le_mul (weight_budget h nb j) (weights hj top)
    (prod_nonneg fun _ _ => by positivity) (by norm_num)).trans (by norm_num))

end BabaiDiameter.LogLog.Cyclo
