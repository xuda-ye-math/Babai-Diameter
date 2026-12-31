import BabaiDiameter.LogLog.QuantumPrefix

/-! Cutting a state at eigenvalue 1 / (d √k). The entropy excess bounds
the discarded mass, and the trace bounds the dimension retained. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

private def indicator (d k x : ℝ) : ℝ := if (d * Real.sqrt k)⁻¹ ≤ x then 1 else 0

private theorem indicator_le {d k x : ℝ} (hd : 0 < d) (hk : 0 < k) (hx : 0 ≤ x) :
    indicator d k x ≤ d * Real.sqrt k * x := by
  unfold indicator
  split
  · rename_i h
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at h
    rwa [mul_comm]
  · positivity

private theorem discarded {d k x : ℝ} (hd : 0 < d) (hk : 0 < k) (hx : 0 ≤ x)
    (ub : x ≤ d⁻¹) :
    (x - indicator d k x * x) * (log k / 2) ≤ negMulLog x - x * log d := by
  rcases hx.eq_or_lt with h|p
  · subst x
    simp
  unfold indicator
  rw [negMulLog_def]
  split
  · have t := Real.log_le_log p ub
    rw [log_inv] at t
    linarith only [mul_le_mul_of_nonneg_left t hx]
  · rename_i h
    have t := Real.log_le_log p (le_of_not_ge h)
    rw [log_inv,log_mul hd.ne' (by positivity),log_sqrt hk.le] at t
    linarith only [mul_le_mul_of_nonneg_left t hx]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ]

theorem spectral_cut {Ω : Matrix (κ × ι) (κ × ι) ℂ} {η : ℝ}
    (k2 : 2 ≤ (Fintype.card κ:ℝ)) (h : State Ω)
    (ub : Ω ≤ (Fintype.card ι:ℝ)⁻¹ • 1) (_hη : 0 ≤ η)
    (small : entropy Ω - log (Fintype.card ι) ≤ η * log (Fintype.card κ)) :
    ∃ Q : Matrix (κ × ι) (κ × ι) ℂ, 0 ≤ Q ∧ Q ≤ 1 ∧
      Q.trace.re ≤ (Fintype.card ι:ℝ) * Real.sqrt (Fintype.card κ) ∧
      1 - 2*η ≤ (Q * Ω).trace.re := by
  let d : ℝ := Fintype.card ι
  let k : ℝ := Fintype.card κ
  have hd : 0 < d := by unfold d; positivity
  have hk : 1 < k := by unfold k; linarith
  have kp : 0 < k := zero_lt_one.trans hk
  have D := h.1.isHermitian.isDiagonalization
  have z := D.posSemidef_iff.mp h.1
  have l := D.le_smul_one_iff.mp ub
  have s := D.re_trace_eq
  rw [RCLike.re_to_complex,h.re] at s
  have q := D.cfc (indicator d k)
  refine ⟨cfc (indicator d k) Ω,?_,?_,?_,?_⟩
  · apply (q.posSemidef_iff.mpr _).nonneg
    intro i
    unfold indicator
    split <;> norm_num
  · simpa only [one_smul] using (q.le_smul_one_iff (c:=1)).mpr
      (fun i => by unfold indicator; split <;> norm_num)
  · rw [← RCLike.re_to_complex,q.re_trace_eq]
    apply (Finset.sum_le_sum fun i _ => indicator_le hd kp (z i)).trans_eq
    rw [← Finset.mul_sum,← s,mul_one]
  · have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => discarded hd kp (z i) (l i)
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← s,← entropy_eq_sum D,one_mul] at b
    rw [← RCLike.re_to_complex,(q.mul D).re_trace_eq]
    apply (mul_le_mul_iff_left₀ (Real.log_pos hk)).mp
    change entropy Ω - log d ≤ η * log k at small
    linarith only [b,small]

end BabaiDiameter.LogLog.Quantum
