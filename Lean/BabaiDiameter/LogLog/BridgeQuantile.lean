import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Quantile transport for positive continuous densities on the real line. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem quantiles {f : ℝ → ℝ} (cont : Continuous f) (pos : ∀ x, 0 < f x)
    (int : Integrable f) :
    ∃ Q q : ℝ → ℝ, ∀ u ∈ Ioo (0:ℝ) 1,
      HasDerivAt Q (q u) u ∧ 0 < q u ∧ f (Q u) * q u = ∫ x, f x := by
  let I := ∫ x, f x
  have ip : 0 < I :=
    integral_pos_of_integrable_nonneg_ne_zero cont int (fun x => (pos x).le) (pos 0).ne'
  let F := fun x : ℝ => (∫ y in Iic x, f y) / I
  have dF (x : ℝ) : HasDerivAt F (f x / I) x := by
    apply HasDerivAt.div_const
    have h := intervalIntegral.integral_hasDerivAt_right
      (cont.intervalIntegrable (0:ℝ) x) (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
    have k := h.add_const (∫ y in Iic (0:ℝ), f y)
    convert k using 1
    ext y
    rw [← intervalIntegral.integral_Iic_sub_Iic int.integrableOn int.integrableOn,sub_add_cancel]
  have mono : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(dF x).deriv]
    exact div_pos (pos x) ip
  have bot : Tendsto F atBot (𝓝 0) := by
    simpa only [F,zero_div,id_eq] using
      (tendsto_integral_Iic_zero (μ := volume) (f := f) (tendsto_id (α:=ℝ))).div_const I
  have top : Tendsto F atTop (𝓝 1) := by
    have h := ((tendsto_integral_Ioi_zero (μ := volume) (f := f)
      (tendsto_id (α:=ℝ))).const_sub I).div_const I
    rw [sub_zero,div_self ip.ne'] at h
    apply h.congr'
    exact Eventually.of_forall fun y => by
      change (I - ∫ x in Ioi y, f x) / I = _
      rw [sub_eq_iff_eq_add.mpr
        (intervalIntegral.integral_Iic_add_Ioi int.integrableOn int.integrableOn).symm]
  let Q := Function.invFun F
  have eq {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : F (Q u) = u := by
    obtain ⟨x,hx⟩ := (bot.eventually (gt_mem_nhds hu.1)).exists
    obtain ⟨y,hy⟩ := (top.eventually (lt_mem_nhds hu.2)).exists
    exact Function.invFun_eq (intermediate_value_univ x y
      (continuous_iff_continuousAt.mpr fun z => (dF z).continuousAt) ⟨hx.le,hy.le⟩)
  refine ⟨Q,fun u => (f (Q u) / I)⁻¹,?_⟩
  intro u hu
  have hfg : ∀ᶠ v in 𝓝 u, F (Q v) = v := Eventually.mono (isOpen_Ioo.mem_nhds hu) fun _ h => eq h
  have c : ContinuousAt Q u := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have v := mono ha
      rw [eq hu] at v
      filter_upwards [hfg,lt_mem_nhds v] with y hy hy'
      exact mono.lt_iff_lt.mp (by rw [hy]; exact hy')
    · intro a ha
      have v := mono ha
      rw [eq hu] at v
      filter_upwards [hfg,gt_mem_nhds v] with y hy hy'
      exact mono.lt_iff_lt.mp (by rw [hy]; exact hy')
  have p := div_pos (pos (Q u)) ip
  refine ⟨HasDerivAt.of_local_left_inverse c (dF _) p.ne' hfg,inv_pos.mpr p,?_⟩
  change f (Q u) * (f (Q u) / I)⁻¹ = I
  rw [inv_div,mul_div_cancel₀ _ (pos _).ne']

theorem positive_mixture {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < a*x+b*y := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add,show b=1 by linarith,one_mul]
    exact hy
  exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

/-- The one-dimensional integral inequality uses the interpolated quantiles.
Integrating over just their image is enough. -/
theorem line_marginal {f g h : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (ph : ∀ x, 0 ≤ h x)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    (mix : ∀ x y, (f x)^a * (g y)^b ≤ h (a*x + b*y)) :
    (∫ x, f x)^a * (∫ x, g x)^b ≤ ∫ x, h x := by
  obtain ⟨Q,q,hq⟩ := quantiles cf pf fi
  obtain ⟨R,r,hr⟩ := quantiles cg pg gi
  let T := fun x => a * Q x + b * R x
  let t := fun x => a * q x + b * r x
  have der (u) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt T (t u) u :=
    ((hq u hu).1.const_mul a).add ((hr u hu).1.const_mul b)
  have pos (u) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < t u :=
    positive_mixture ha hb sum (hq u hu).2.1 (hr u hu).2.1
  have mono : StrictMonoOn T (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun u hu => (der u hu).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Ioo] at hu
    rw [(der u hu).deriv]
    exact pos u hu
  have d := fun u hu => (der u hu).hasDerivWithinAt (s:=Ioo 0 1)
  refine le_trans ?_ (setIntegral_le_integral (s:=T '' Ioo 0 1) hi
    (Eventually.of_forall fun x => ph x))
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo d mono.injOn]
  let c := (∫ x, f x)^a * (∫ x, g x)^b
  have eq : c = ∫ _ in Ioo (0:ℝ) 1, c := by
    rw [setIntegral_const,volume_real_Ioo]
    norm_num
  refine le_trans eq.le (setIntegral_mono_on (integrableOn_const (by simp))
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo d mono.injOn h).mp
      hi.integrableOn) measurableSet_Ioo ?_)
  intro u hu
  obtain ⟨_,qp,qe⟩ := hq u hu
  obtain ⟨_,rp,re⟩ := hr u hu
  rw [smul_eq_mul,abs_of_pos (pos u hu)]
  have k := geom_mean_le_arith_mean2_weighted ha hb qp.le rp.le sum
  apply le_trans _ (mul_le_mul k (mix (Q u) (R u))
    (mul_nonneg (rpow_nonneg (pf _).le _) (rpow_nonneg (pg _).le _)) (pos u hu).le)
  unfold c
  rw [← qe,← re, mul_rpow (pf _).le qp.le,mul_rpow (pg _).le rp.le]
  exact le_of_eq (by ring)

end BabaiDiameter.LogLog.Bridge
