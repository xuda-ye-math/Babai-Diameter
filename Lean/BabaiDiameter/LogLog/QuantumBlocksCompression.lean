import BabaiDiameter.LogLog.QuantumBlocksHalf

/-! A family of spectral projections whose total rank is controlled
by the original rank, including zero-mass cells. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

variable [Fintype I] [DecidableEq I] {ρ P B : Matrix I I ℂ}

theorem compress (hp : IsStarProjection P) (hb : IsStarProjection B) :
    (B*P*B).PosSemidef ∧ B*P*B ≤ 1 := by
  have pos := hp.posSemidef.mul_mul_conjTranspose_same B
  have neg := hp.one_sub.posSemidef.mul_mul_conjTranspose_same B
  rw [hb.isHermitian.eq] at pos neg
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hb.mul_self] at neg
  exact ⟨pos,(Matrix.le_iff.mpr neg).trans hb.le_one⟩

theorem split_trace [Fintype J] (b : I → J) (P : Matrix I I ℂ) :
    (∑ j, (trace (mask b j*P*mask b j)).re) = P.trace.re := by
  have h (j : J) : trace (mask b j*P*mask b j) = trace (mask b j*P) := by
    rw [trace_mul_cycle,(mask_proj b j).mul_self]
  simp_rw [h]
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,mask_sum,Matrix.one_mul]

theorem projections [Fintype J] (st : State ρ) (rank : (ρ.rank:ℝ) ≤ 2*d)
    (b : I → J) :
    ∃ Q : J → Matrix I I ℂ, (∀ j, IsStarProjection (Q j)) ∧
      (∑ j, ((Q j).rank:ℝ)) ≤ 4*d ∧
      (∑ j, ((1-Q j)*mask b j*CFC.sqrt ρ).frobeniusNorm^2) ≤ 4*off (CFC.sqrt ρ) b := by
  obtain ⟨P,hp,rp,eq⟩ := support_root st
  have h (j : J) := compress hp (mask_proj b j)
  choose Q proj cap le using fun j => half_projection (h j).1 (h j).2
  refine ⟨Q,proj,?_,?_⟩
  · apply (sum_le_sum (s:=univ) (fun j _ => cap j)).trans
    rw [← Finset.mul_sum,split_trace,hp.trace_eq_rank,rp,Complex.natCast_re]
    linarith only [rank]
  apply (sum_le_sum (s:=univ)
    (fun j _ => loss hp (mask_proj b j) (proj j) (le j) _ eq)).trans_eq
  rw [← Finset.mul_sum,comm_sum]
  ring

theorem empty_loss [Fintype J] (st : State ρ) (b : I → J)
    (Q : J → Matrix I I ℂ) (j : J) (z : (Q j).rank = 0) :
    cell (fun i => (ρ i i).re) b j = ((1-Q j)*mask b j*CFC.sqrt ρ).frobeniusNorm^2 := by
  rw [rank_eq_zero_iff.mp z,sub_zero,Matrix.one_mul,mask_weight st]

theorem budget (big : 10^10 ≤ m) :
    4*(1/m^40) ≤ 1/m^30 ∧ 1/m^30 ≤ 1/m := by
  have p : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le p
  constructor
  · field_simp
    have q : m^1 ≤ m^10 := pow_le_pow_right₀ p (by decide)
    rw [pow_one] at q
    linarith only [big,q]
  exact one_div_le_one_div_of_le mp (by simpa using pow_le_pow_right₀ p (show 1 ≤ 30 by decide))

end Cluster
end BabaiDiameter.LogLog.Quantum
