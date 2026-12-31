import BabaiDiameter.LogLog.BridgeSegmentStrip

/-! A quadratic moment generating function bound forces the vector mean to vanish. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Proxy
variable {d : ℕ} {ι : Type} [Fintype ι] {μ : Law ι} {b : ι → E d} {q : ℝ}

theorem inner_mean (h : Proxy μ b q) (u : E d) :
    ⟪u,∑ i, μ.mass i • b i⟫ ≤ q * ‖u‖^2/2 := by
  have e := convexOn_exp.map_sum_le (fun i _ => μ.mass_nonneg i)
    μ.sum_mass (fun i _ => mem_univ (⟪u,b i⟫))
  have k := h u
  rw [μ.ex_eq_sum_mass] at k
  simp only [smul_eq_mul] at e
  rw [inner_sum]
  simp only [inner_smul_right]
  exact exp_le_exp.mp (e.trans k)

theorem mean_zero (h : Proxy μ b q) : ∑ i, μ.mass i • b i = 0 := by
  let m := ∑ i, μ.mass i • b i
  let r := (|q|+1)⁻¹
  have rp : 0 < r := by unfold r; positivity
  have s : q*r ≤ 1 := by
    rw [show r = (|q|+1)⁻¹ by rfl,← div_eq_mul_inv,div_le_one (by positivity)]
    exact (le_abs_self q).trans (le_add_of_nonneg_right zero_le_one)
  have e : ⟪r • m,m⟫ ≤ q * ‖r • m‖^2/2 := h.inner_mean _
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg rp.le,
    mul_pow] at e
  have k := mul_le_mul_of_nonneg_right s (mul_nonneg rp.le (sq_nonneg ‖m‖))
  by_contra ne
  have p := mul_pos rp (sq_pos_of_pos (norm_pos_iff.mpr (show m ≠ 0 from ne)))
  linarith only [e,k,p]

theorem centered_at {a : ι → E d} {m : E d}
    (h : Proxy μ (fun i => a i-m) q) : ∑ i, μ.mass i • a i = m := by
  have e := h.mean_zero
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,μ.sum_mass,one_smul] at e
  exact sub_eq_zero.mp e

end Proxy

end BabaiDiameter.LogLog.Bridge
