import BabaiDiameter.LogLog.BridgeStripGram

/-! Columns of the spectral commutator away from the open strip. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

namespace Diag
variable (q : Diag A) {θ δ : ℝ} (V : E d →L[ℝ] E d)

def band (θ δ : ℝ) := Finset.univ.filter (fun i => |q.val i - θ| < δ)

theorem comm_entry (i j : Fin d) :
    ⟪q.b i,comm A V (q.b j)⟫ = (q.val i-q.val j) * ⟪q.b i,V (q.b j)⟫ := by
  rw [comm, sub_apply, comp_apply, comp_apply, inner_sub_right, q.coord, q.eig, map_smul,
    real_inner_smul_right, sub_mul]

theorem comm_column (j : Fin d) :
    ‖comm A V (q.b j)‖^2 = ∑ i, (q.val i-q.val j)^2 * ⟪q.b i,V (q.b j)⟫^2 := by
  rw [← q.b.sum_sq_inner_right]
  simp only [q.comm_entry,mul_pow]

theorem bit_gap (δp : 0 < δ) (i j : Fin d) (hj : j ∉ q.band θ δ) :
    δ^2 * (q.bit θ i - q.bit θ j)^2 ≤ (q.val i - q.val j)^2 := by
  simp only [band,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hj
  rw [← mul_pow,← sq_abs,← sq_abs (q.val i-q.val j)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  rw [abs_mul,abs_of_pos δp]
  unfold bit
  by_cases hi : θ < q.val i <;> by_cases hj' : θ < q.val j <;> simp only [hi,hj',↓reduceIte]
  · simp
  · rw [sub_zero,abs_one,mul_one]
    rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hj'))] at hj
    exact le_trans (by linarith only [hj,hi]) (le_abs_self _)
  · rw [zero_sub,abs_neg,abs_one,mul_one]
    rw [abs_of_pos (sub_pos.mpr hj')] at hj
    exact le_trans (by linarith only [hj,hi]) (neg_le_abs _)
  · simp

theorem column_out (δp : 0 < δ) (j : Fin d) (hj : j ∉ q.band θ δ) :
    ‖comm (q.P θ) V (q.b j)‖^2 ≤ ‖comm A V (q.b j)‖^2 / δ^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos δp),mul_comm,q.comm_column]
  change δ^2 * ‖comm (q.P θ) V ((q.projected θ).b j)‖^2 ≤ _
  rw [(q.projected θ).comm_column,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (q.bit_gap δp i j hj) (sq_nonneg _)

end Diag

end Strip

end BabaiDiameter.LogLog.Bridge
