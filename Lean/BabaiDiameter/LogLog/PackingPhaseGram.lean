import BabaiDiameter.Phases.Pairing
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! For separated approximate eigendirections the compressed Gram matrix is
strictly diagonally dominant. Pairing on just one side costs one compression error. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.PhaseRows
open Matrix Real Finset HS
open scoped Classical commutatorElement

variable {I X : Type} [Fintype I] [Fintype X] {Q : Matrix I I ℂ} {δ : ℝ}

private theorem compressed_rank (proj : IsStarProjection Q) [DecidableEq I]
    (w : X → Matrix I I ℂ) :
    (Matrix.of (fun i j => pair (w i) (Q*w j*Q))).rank ≤ Q.rank^2 := by
  obtain ⟨W,_,eq⟩ := proj.exists_isometry
  let Z : Matrix (Fin Q.rank × Fin Q.rank) X ℂ := Matrix.of fun v x => HS.vec (Wᴴ*w x*W) v
  have gram : Zᴴ*Z = Matrix.of (fun i j => pair (w i) (Q*w j*Q)) := by
    ext i j
    have entry : (Zᴴ*Z) i j = pair (Wᴴ*w i*W) (Wᴴ*w j*W) := by rw [← vec_ip]; rfl
    rw [entry,Matrix.of_apply,pair,pair,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose]
    conv_rhs => rw [← eq]
    rw [Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [← gram]
  have bound := (rank_mul_le_right Zᴴ Z).trans (rank_le_card_height Z)
  simpa only [Fintype.card_prod,Fintype.card_fin,sq] using bound

variable [DecidableEq I]

theorem gram (proj : IsStarProjection Q) (dn : 0 ≤ δ) (ds : δ ≤ 1/10)
    (small : (Q.rank:ℝ)^2 * (7*δ) ≤ 1/2) (w : X → Matrix I I ℂ)
    (unit : ∀ i, (w i).frobeniusNorm = 1)
    (leak : ∀ i, (w i-Q*w i*Q).frobeniusNorm ≤ 3*δ^2)
    (off : ∀ i j, i ≠ j → ‖pair (w i) (w j)‖ ≤ 4*δ) :
    Fintype.card X ≤ Q.rank^2 := by
  by_contra! many
  let L := Fin (Q.rank^2+1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := L) (β := X)
    ((Fintype.card_fin _).le.trans many)
  let P := Matrix.of (fun i j : L => pair (w (e i)) (Q*w (e j)*Q))
  have err (i j : L) : ‖pair (w (e i)) (w (e j)) - P i j‖ ≤ 3*δ := by
    change ‖pair _ _ - pair _ _‖ ≤ _
    rw [← pair_sub]
    apply (pair_le _ _).trans
    rw [unit,one_mul]
    exact (leak _).trans (mul_le_mul_of_nonneg_left (sq_le dn (by linarith only [ds]))
      (by norm_num))
  have diagonal (i : L) : 1/2 < ‖P i i‖ := by
    have u := err i i
    rw [pair_self,unit,one_pow,Complex.ofReal_one] at u
    have r := norm_le_norm_add_norm_sub (P i i) 1
    rw [norm_one,norm_sub_rev] at r
    linarith only [u,r,ds]
  have upper (i j : L) (ne : i ≠ j) : ‖P i j‖ ≤ 7*δ := by
    have r := norm_le_norm_add_norm_sub (pair (w (e i)) (w (e j))) (P i j)
    linarith only [r,err i j,off _ _ (e.injective.ne ne)]
  have det : P.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    apply lt_of_le_of_lt _ (diagonal i)
    refine le_trans ?_ small
    have h := sum_le_card_nsmul (univ.erase i) (fun j => ‖P i j‖) (7*δ)
      (fun j hj => upper i j (ne_of_mem_erase hj).symm)
    simpa only [nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,L,
      Fintype.card_fin,Nat.add_sub_cancel,Nat.cast_pow] using h
  have bound : P.rank ≤ Q.rank^2 := compressed_rank proj (fun i => w (e i))
  rw [rank_of_det_ne_zero det] at bound
  exact (Nat.not_succ_le_self _) ((Fintype.card_fin _).symm.le.trans bound)

end BabaiDiameter.LogLog.Packing.PhaseRows
