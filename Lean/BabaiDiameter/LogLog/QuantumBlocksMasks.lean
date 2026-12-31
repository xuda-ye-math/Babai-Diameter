import BabaiDiameter.LogLog.QuantumInvariant

/-! Partition masks, their masses and the off-block Hilbert–Schmidt cost. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

def mask {I J : Type} [DecidableEq I] (b : I → J) (j : J) : Matrix I I ℂ :=
  diagonal (fun i => if b i = j then 1 else 0)

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

def cell [Fintype I] (w : I → ℝ) (b : I → J) (j : J) :=
  ∑ i, if b i = j then w i else 0

def off [Fintype I] (R : Matrix I I ℂ) (b : I → J) : ℝ :=
  ∑ i, ∑ j, if b i = b j then 0 else ‖R i j‖^2

variable [Fintype I]

theorem cell_pos {w : I → ℝ} (nn : ∀ i, 0 ≤ w i) (b : I → J) (j : J) :
    0 ≤ cell w b j := by
  apply sum_nonneg
  intro i _
  split
  · exact nn i
  exact le_rfl

theorem cell_sum [Fintype J] (w : I → ℝ) (b : I → J) : ∑ j, cell w b j = ∑ i, w i := by
  unfold cell
  rw [sum_comm]
  simp

theorem off_refine (R : Matrix I I ℂ) (b : I → J) (c : I → K) :
    off R (fun i => (b i,c i)) ≤ off R b + off R c := by
  unfold off
  simp only [Prod.mk.injEq,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases x : b i = b j <;> by_cases y : c i = c j <;> simp [x,y]

variable [DecidableEq I]

theorem mask_proj (b : I → J) (j : J) : IsStarProjection (mask b j) := by
  constructor
  · change mask b j * mask b j = mask b j
    rw [mask,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  change (mask b j)ᴴ = mask b j
  simp [mask]

omit [Fintype I] in
theorem mask_sum [Fintype J] (b : I → J) : ∑ j, mask b j = 1 := by
  ext i k
  by_cases h : i = k
  · subst k
    simp [Matrix.sum_apply,mask]
  simp [Matrix.sum_apply,mask,h]

theorem mask_weight {ρ : Matrix I I ℂ} (st : State ρ) (b : I → J) (j : J) :
    (mask b j*CFC.sqrt ρ).frobeniusNorm^2 = cell (fun i => (ρ i i).re) b j := by
  rw [Stationary.weighted_sq st,(mask_proj b j).isHermitian.eq,(mask_proj b j).mul_self,
    trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,mask,mul_diagonal]
  split <;> simp

theorem crossing [Fintype J] (x y : J) (z : ℂ) :
    (∑ l, ‖(if x = l then (1:ℂ) else 0)*z-z*(if y = l then 1 else 0)‖^2) =
    2*(if x = y then 0 else ‖z‖^2) := by
  by_cases h : x = y
  · subst y
    simp [mul_comm z]
  have eq (l : J) : ‖(if x = l then (1:ℂ) else 0)*z-z*(if y = l then 1 else 0)‖^2 =
      (if x = l then ‖z‖^2 else 0) + (if y = l then ‖z‖^2 else 0) := by
    by_cases hx : x = l
    · subst l
      simp [Ne.symm h]
    by_cases hy : y = l <;> simp [hx,hy]
  simp_rw [eq]
  simp [sum_add_distrib,h,two_mul]

theorem comm_sum [Fintype J] (R : Matrix I I ℂ) (b : I → J) :
    ∑ l, (mask b l*R-R*mask b l).frobeniusNorm^2 = 2*off R b := by
  simp only [frobeniusNorm_sq,Matrix.sub_apply,mask,diagonal_mul,mul_diagonal]
  rw [sum_comm,off,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,Finset.mul_sum]
  exact sum_congr rfl fun j _ => crossing (b i) (b j) (R i j)

end Cluster
end BabaiDiameter.LogLog.Quantum
