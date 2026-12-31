import BabaiDiameter.LogLog.BridgeFluctuation

/-! The averaged one-step comparison. The error is quadratic in the
fraction of the remaining variance spent in this step. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

def Region.score (s : Region d) (r : ℝ) (x z : E d) :=
  ‖s.mean r x-z‖^2 - s.spread r x

namespace Split

variable (c : Split) (s : Region d) (x z : E d)

theorem inner_int :
    Integrable (fun p => ⟪c.future s x p-z,p.2⟫) (c.draws s x) := by
  have := c.probability s x
  exact int_inner ((c.future_L2 s x).sub (memLp_const z)) (c.noise_L2 s x)

theorem fluctuation_mean :
    (∫ p, ‖c.future s x p - c.base s x‖^2 ∂c.draws s x) -
    c.h * (∫ p, ⟪c.future s x p-z,p.2⟫ ∂c.draws s x) ≤ c.w^2 * s.spread c.r x := by
  let μ := c.draws s x
  have i : Integrable (fun p => c.w^2 * ‖p.1-s.mean c.r x‖^2) μ :=
    (c.centered_L2 s x).norm.integrable_sq.const_mul _
  have j := (c.noise_int s x).const_mul c.w
  have k : Integrable (fun p => c.w^2 * ‖p.1-s.mean c.r x‖^2 +
      c.w * ⟪c.noise_part s x p.2,p.1-s.mean c.r x⟫) μ := i.add j
  have z₀ := c.start_zero s x z
  have z₁ := c.noise_zero s x
  have v := integral_mono
    ((c.future_sq s x (c.base s x)).sub' ((c.inner_int s x z).const_mul c.h))
    (k.add (c.start_int s x z)) (fun p => c.fluctuation s x p z)
  simp only [Pi.add_apply] at v
  rw [integral_sub (c.future_sq s x _) ((c.inner_int s x z).const_mul c.h),
    integral_add k (c.start_int s x z),integral_add i j] at v
  simp only [μ,integral_const_mul,z₀,z₁,c.start_variance s x,mul_zero,add_zero] at v
  exact v

theorem score_int :
    Integrable (fun p => s.score c.t (c.jump x p) (z+c.h • p.2)) (c.draws s x) := by
  have := c.probability s x
  exact (((c.future_L2 s x).sub ((memLp_const z).add
    ((c.noise_L2 s x).const_smul c.h))).norm.integrable_sq).sub (c.spread_int s x)

theorem expand_score :
    (∫ p, s.score c.t (c.jump x p) (z+c.h • p.2) ∂c.draws s x) =
      (∫ p, ‖c.future s x p-z‖^2 ∂c.draws s x) -
      2 * c.h * (∫ p, ⟪c.future s x p-z,p.2⟫ ∂c.draws s x) +
      c.h^2 * d - (∫ p, s.spread c.t (c.jump x p) ∂c.draws s x) := by
  have i := c.future_sq s x z
  have j := (c.inner_int s x z).const_mul (2*c.h)
  have k := (c.noise_L2 s x).norm.integrable_sq.const_mul (c.h^2)
  have l : Integrable (fun p => ‖c.future s x p-z‖^2 -
      2*c.h*⟪c.future s x p-z,p.2⟫ + c.h^2 * ‖p.2‖^2) (c.draws s x) := (i.sub' j).add k
  rw [← c.noise_variance s x,← integral_const_mul (2*c.h),← integral_const_mul (c.h^2),
    ← integral_sub i j,← integral_add (i.sub' j) k,← integral_sub l (c.spread_int s x)]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only [Region.score,future]
  rw [← sub_sub,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,
    Real.norm_of_nonneg c.hp.le]
  ring

theorem comparison :
    (∫ p, s.score c.t (c.jump x p) (z+c.h • p.2) ∂c.draws s x) ≤
      s.score c.r x z + d*c.h^2 + 2*c.w^2*(d*c.r^2) := by
  rw [c.expand_score]
  have v := c.decomposition s x z
  rw [s.centered c.rp] at v
  have m := s.minimize c.rp (c.base s x) x
  rw [← c.decomposition s x (c.base s x)] at m
  have k : s.spread c.r x ≤ d*c.r^2 := s.trace_bound c.rp x
  unfold Region.score
  linarith only [v,m,c.fluctuation_mean s x z,mul_le_mul_of_nonneg_left k (sq_nonneg c.w)]

end Split

end BabaiDiameter.LogLog.Bridge
