import BabaiDiameter.LogLog.BridgeDilation

/-! A differentiable minorant of the logarithmic mass increment.
The conditional law stays fixed throughout each comparison. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem logRatio_expand (h : ℝ) (u z : E d) :
    logRatio h u z = d*h + ((1 - exp h ^ 2)/2 * ‖z‖^2 + (exp h-1)*⟪u,z⟫) := by
  unfold logRatio
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_of_nonneg (exp_nonneg _),
    real_inner_smul_left,real_inner_comm u z]
  ring

namespace Region

variable (s : Region d)

def radial (t : ℝ) (u : E d) (h : ℝ) : ℝ :=
  d*h + ((1 - exp h ^ 2)/2 * (s.stretch t).moment 1 0 u +
    (exp h-1) * ⟪u,(s.stretch t).mean 1 u⟫)

def slope (t : ℝ) (u : E d) : ℝ :=
  d - (s.stretch t).moment 1 0 u + ⟪u,(s.stretch t).mean 1 u⟫

theorem radial_integral (t h : ℝ) (u : E d) :
    Integrable (logRatio h u) ((s.stretch t).law 1 u) ∧
      (∫ z, logRatio h u z ∂(s.stretch t).law 1 u) = s.radial t u h := by
  let p := s.stretch t
  have := p.probability zero_lt_one u
  have i := ((p.square zero_lt_one u).norm.integrable_sq).const_mul ((1-exp h^2)/2)
  have j := ((p.int zero_lt_one u).const_inner (𝕜:=ℝ) u).const_mul (exp h-1)
  have k : Integrable (fun z => ((1-exp h^2)/2)*‖z‖^2 + (exp h-1)*⟪u,z⟫) (p.law 1 u) :=
    i.add j
  have e : logRatio h u = fun z => d*h + ((1 - exp h ^ 2)/2 * ‖z‖^2 + (exp h-1)*⟪u,z⟫) :=
    funext (logRatio_expand h u)
  rw [e]
  refine ⟨(integrable_const _).add k,?_⟩
  rw [integral_add (integrable_const _) k,integral_const,probReal_univ,one_smul,
    integral_add i j,integral_const_mul,integral_const_mul,integral_inner (p.int zero_lt_one u)]
  simp only [radial,moment,sub_zero,mean,p]

theorem radial_bound (t h : ℝ) (u : E d) :
    s.radial t u h ≤ s.profile (t+h) u - s.profile t u := by
  have := (s.stretch t).probability zero_lt_one u
  obtain ⟨i,e⟩ := s.radial_integral t h u
  have j := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) i (s.ratio_int t h u)
  rw [e,s.ratio] at j
  have v := log_le_log (exp_pos _) j
  rw [log_exp,log_mul (inv_pos.mpr (s.vol_pos _ _)).ne' (s.vol_pos _ _).ne',log_inv] at v
  unfold profile
  linarith only [v]

theorem radial_zero (t : ℝ) (u : E d) : s.radial t u 0 = 0 := by simp [radial]

theorem radial_derivative (t : ℝ) (u : E d) :
    HasDerivAt (s.radial t u) (s.slope t u) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul (d:ℝ)).fun_add
    ((((((hasDerivAt_exp 0).fun_pow 2).const_sub 1).div_const 2).mul_const
      ((s.stretch t).moment 1 0 u)).fun_add
      (((hasDerivAt_exp 0).sub_const 1).mul_const ⟪u,(s.stretch t).mean 1 u⟫))
  convert h using 1
  · rfl
  unfold slope
  rw [exp_zero]
  norm_num
  ring

theorem slope_nonneg (h : (0:E d) ∈ s.carrier) (t : ℝ) (u : E d) : 0 ≤ s.slope t u := by
  apply ge_of_tendsto (s.radial_derivative t u).tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have low : δ ≤ 0 := (show δ < 0 from hδ).le
  rw [zero_add,s.radial_zero,sub_zero,smul_eq_mul]
  apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr low)
  exact (s.radial_bound t δ u).trans
    (sub_nonpos.mpr (s.profile_mono h u (add_le_of_nonpos_right low)))

end Region

end BabaiDiameter.LogLog.Bridge
