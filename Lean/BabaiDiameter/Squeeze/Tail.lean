import BabaiDiameter.Spectral.Cut
import BabaiDiameter.Balance.Gram

/-! Only the tail energy matters for the packing estimate. No gap in the
spectrum is required. -/
set_option autoImplicit false
namespace BabaiDiameter.Squeeze
open Matrix Real Finset Balance
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {s t : ℝ} {n : ℕ}

theorem tail_bound (ha : A.PosSemidef) (tp : 0 ≤ t) :
    (A-spectralCut A t*A).frobeniusNorm^2 ≤ t*A.trace.re := by
  have d := ha.isHermitian.isDiagonalization
  have nn := d.posSemidef_iff.mp ha
  have tr : ∑ i, ha.isHermitian.eigenvalues i = A.trace.re := d.re_trace_eq.symm
  rw [spectralCut,(d.sub ((d.cfc _).mul d)).frobeniusNorm_sq,← tr,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have pos := nn i
  unfold above
  split_ifs with h
  · rw [one_mul,sub_self]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg tp pos
  · rw [zero_mul,sub_zero,sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt h) pos

theorem cut (L : Fin n → Matrix I I ℂ) (size : ∀ i, (L i).frobeniusNorm = s)
    (np : (0:ℝ) < n) (sp : 0 ≤ s) :
    ∃ P : Matrix I I ℂ, IsStarProjection P ∧ (P.rank:ℝ) ≤ 10^100*s^2 ∧
      (gram L-P*gram L).frobeniusNorm ≤ n*s/10^50 := by
  have tr : (gram L).trace.re = n*s^2 := by simp [gram_trace,size]
  have pos := gram_pos L
  let t := (n:ℝ)/10^100
  refine ⟨_,cut_projection pos.isHermitian t,?_,?_⟩
  · have le := cut_count pos t
    rw [tr] at le
    apply le_of_mul_le_mul_left _ np
    unfold t at *
    linarith only [le]
  · have le := tail_bound pos (by unfold t; positivity : 0 ≤ t)
    rw [tr] at le
    apply le_of_sq_le_sq _ (by positivity)
    exact le.trans_eq (by unfold t; ring)

end BabaiDiameter.Squeeze
