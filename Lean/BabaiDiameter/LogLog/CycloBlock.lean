import BabaiDiameter.LogLog.CycloCoefficient
import BabaiDiameter.LogLog.CycloProjection
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The polynomial part of the sequence contributed by one generalized eigenspace. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset

variable {d : ℕ} {z : ℂ} {b : ℕ → ℂ}

def block (z : ℂ) (d : ℕ) (b : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ range d, C (b k / z^k / k.factorial) * descPochhammer ℂ k

theorem block_degree (z : ℂ) (hd : 1 ≤ d) (b : ℕ → ℂ) : (block z d b).natDegree < d := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hd (Nat.zero_lt_one))
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_sub_one_of_lt (mem_range.mp hk)

theorem block_coeff (z : ℂ) (hd : 1 ≤ d) (b : ℕ → ℂ) :
    (block z d b).coeff (d-1) = b (d-1) / z^(d-1) / (d-1).factorial := by
  rw [block,finsetSum_coeff,sum_eq_single_of_mem (d-1) (mem_range.mpr (by omega))]
  · have t := (monic_descPochhammer ℂ (d-1)).coeff_natDegree
    rw [descPochhammer_natDegree] at t
    rw [coeff_C_mul,t,mul_one]
  · intro k hk ne
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt,mul_zero]
    rw [descPochhammer_natDegree]
    have := mem_range.mp hk
    omega

theorem block_eval (z : ℂ) (d : ℕ) (b : ℕ → ℂ) (i : ℕ) :
    (block z d b).eval (i:ℂ) = ∑ k ∈ range d, (i.choose k:ℂ) * (b k / z^k) := by
  rw [block,eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div]
  ring

theorem block_sequence (hz : z ≠ 0) (vanish : ∀ k, d ≤ k → b k = 0) (i : ℕ) :
    z^i * (block z d b).eval (i:ℂ) = ∑ k ∈ range (i+1), (i.choose k:ℂ) * z^(i-k) * b k := by
  rw [block_eval,mul_sum]
  apply sum_congr_of_eq_on_inter
  · intro k _ hk
    have lt : i < k := by simpa [mem_range] using hk
    simp [Nat.choose_eq_zero_of_lt lt]
  · intro k _ hk
    simp [vanish k (by simpa using hk)]
  · intro k _ hk
    have le : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
    have e : z^i = z^(i-k) * z^k := by rw [← pow_add,Nat.sub_add_cancel le]
    rw [e]
    field_simp

end BabaiDiameter.LogLog.Cyclo
