import BabaiDiameter.LogLog.BridgePayoff

/-! A pointwise trial bound in terms of distance to the comparison set.
No nearest point is needed for this bound. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {σ c J : ℝ} {D : Set (E d)}

theorem extend_comparison (hs : 0 < σ) (ne : D.Nonempty) (h : E d) (M : ℝ)
    (b : ∀ z ∈ D, σ * ⟪z,h⟫ ≤ M) (x : E d) :
    σ * ⟪x,h⟫ ≤ M + σ * ‖h‖ * Metric.infDist x D := by
  by_cases z : h = 0
  · obtain ⟨y,hy⟩ := ne
    simpa only [z,norm_zero,mul_zero,zero_mul,add_zero,inner_zero_right] using b y hy
  have pos := mul_pos hs (norm_pos_iff.mpr z)
  rw [add_comm M,← sub_le_iff_le_add,← div_le_iff₀' pos,Metric.le_infDist ne]
  intro y hy
  rw [div_le_iff₀' pos,dist_eq_norm]
  have a := mul_le_mul_of_nonneg_left (real_inner_le_norm (x-y) h) hs.le
  rw [inner_sub_left] at a
  linarith only [a,b y hy]

theorem quadratic_payment (hc : 0 < c) (h2 : c ≤ 2) (a b : ℝ) :
    a*b - b^2/(2*c) ≤ a^2 := by
  have v : b^2/4 ≤ b^2/(2*c) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*c)]
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]
  linarith only [v,sq_nonneg (a-b/2)]

namespace Body
variable (K : Body d) {p : E d}

theorem payoff_expand (hc : 0 < c) (σ : ℝ) (p z q : E d) :
    (⟪p+σ • z,q⟫ - ‖q‖^2/(2*c)) - (⟪p+σ • z,p⟫ - ‖p‖^2/(2*c)) =
      σ*⟪z,q-p⟫ + ((c-1)/c)*⟪p,q-p⟫ - ‖q-p‖^2/(2*c) := by
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    real_inner_comm p q]
  field_simp
  ring

theorem gainAt_trial (hc : 0 < c) (h2 : c ≤ 2) (hs : 0 < σ) (ne : D.Nonempty)
    (b : ∀ z ∈ D, ∀ q ∈ K.carrier,
      σ*⟪z,q-p⟫ + ((c-1)/c)*⟪p,q-p⟫ ≤ σ^2 * J) (x : E d) :
    K.gainAt c p (p+σ • x) ≤ σ^2 * J + σ^2 * Metric.infDist x D ^ 2 := by
  let q := K.V c (p+σ • x)
  have a := extend_comparison hs ne (q-p) (σ^2 * J - ((c-1)/c)*⟪p,q-p⟫)
    (fun z hz => le_sub_iff_add_le.mpr (b z hz q (K.V_mem _ _))) x
  unfold gainAt phi
  rw [payoff_expand hc]
  change σ * ⟪x,q-p⟫ + ((c-1)/c)*⟪p,q-p⟫ - ‖q-p‖^2/(2*c) ≤ _
  linarith only [a,quadratic_payment hc h2 (σ * Metric.infDist x D) ‖q-p‖]

theorem P_trial (hc : 0 < c) (h2 : c ≤ 2) (hs : 0 < σ) (ne : D.Nonempty)
    (b : ∀ z ∈ D, ∀ q ∈ K.carrier,
      σ*⟪z,q-p⟫ + ((c-1)/c)*⟪p,q-p⟫ ≤ σ^2 * J) (u : E d) :
    K.P c (σ^2) p (p+σ • u) ≤ σ^2 * J +
      σ^2 * ∫ z, Metric.infDist (z+u) D ^ 2 ∂stdGaussian (E d) := by
  have i : Integrable (fun z => Metric.infDist (z+u) D ^ 2) (stdGaussian (E d)) := by
    obtain ⟨v,hv⟩ := ne
    have l : MemLp (fun z : E d => z+u-v) 2 (stdGaussian (E d)) :=
      (IsGaussian.memLp_two_id.add (memLp_const u)).sub (memLp_const v)
    apply l.norm.integrable_sq.mono'
      ((((Metric.continuous_infDist_pt _).comp (by fun_prop)).pow 2).aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    change ‖Metric.infDist (z+u) D ^ 2‖ ≤ ‖z+u-v‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _),← dist_eq_norm]
    exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hv) _
  obtain ⟨j,e⟩ := K.gainAt_average c (σ^2) p (p+σ • u)
  rw [← e,← integral_const_mul]
  have m : Integrable (fun z => σ^2 * J + σ^2 * Metric.infDist (z+u) D ^ 2) (stdGaussian (E d)) :=
    (integrable_const _).add (i.const_mul _)
  refine (integral_mono j m (fun z => ?_)).trans_eq ?_
  · dsimp only
    rw [sqrt_sq hs.le,add_right_comm,add_assoc,← smul_add]
    exact K.gainAt_trial hc h2 hs ne b (z+u)
  · rw [integral_add (integrable_const _) (i.const_mul _),integral_const,probReal_univ,one_smul]

end Body

end BabaiDiameter.LogLog.Bridge
