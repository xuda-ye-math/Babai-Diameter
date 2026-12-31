import BabaiDiameter.LogLog.BridgeSmooth

/-! Log-concavity of the translated Gaussian mass of a closed convex set. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {B : Set (E d)}

theorem open_std : (stdGaussian (E d)).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)

def mass (B : Set (E d)) (r : ℝ) (x : E d) : ℝ :=
  (stdGaussian (E d)).real {z | x + r • z ∈ B}

theorem mass_pos (inside : (interior B).Nonempty) {r : ℝ} (hr : 0 < r) (x : E d) :
    0 < mass B r x := by
  have : (stdGaussian (E d)).IsOpenPosMeasure := open_std
  have op : IsOpen {z | x + r • z ∈ interior B} :=
    isOpen_interior.preimage (show Continuous (fun z => x + r • z) by fun_prop)
  obtain ⟨y,hy⟩ := inside
  have pos := op.measure_pos (stdGaussian (E d)) ⟨r⁻¹ • (y-x),by
    simpa only [mem_ofPred_eq,smul_inv_smul₀ hr.ne',add_sub_cancel] using hy⟩
  exact ENNReal.toReal_pos (lt_of_lt_of_le pos (measure_mono fun _ hz =>
    (show x + r • _ ∈ B from interior_subset hz))).ne' (measure_ne_top _ _)

theorem infDist_convex (closed : IsClosed B) (cv : Convex ℝ B) (ne : B.Nonempty) :
    ConvexOn ℝ univ (fun x => Metric.infDist x B) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb sum
  obtain ⟨u,hu,ux⟩ := closed.exists_infDist_eq_dist ne x
  obtain ⟨v,hv,vy⟩ := closed.exists_infDist_eq_dist ne y
  refine (Metric.infDist_le_dist_of_mem (cv hu hv ha hb sum)).trans ?_
  dsimp only
  rw [ux,vy,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show a • x+b • y-(a • u+b • v) = a • (x-u) + b • (y-v) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,smul_eq_mul,smul_eq_mul]

def weight (B : Set (E d)) (n : ℕ) (x : E d) : ℝ :=
  exp (-(n : ℝ) * Metric.infDist x B ^ 2)

theorem weight_bump (closed : IsClosed B) (cv : Convex ℝ B) (ne : B.Nonempty) (n : ℕ) :
    Bump (weight B n) := by
  refine ⟨?_,fun _ => exp_pos _,fun _ => exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)),?_⟩
  · exact (continuous_const.mul ((Metric.continuous_infDist_pt B).pow 2)).rexp
  intro x y a b ha hb sum
  have s := ((infDist_convex closed cv ne).pow (fun _ _ => Metric.infDist_nonneg) 2).2
    (mem_univ x) (mem_univ y) ha hb sum
  simp only [Pi.pow_apply,smul_eq_mul] at s
  unfold weight
  rw [rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp,log_exp,
    ← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) n)]

theorem smooth_limit (closed : IsClosed B) (cv : Convex ℝ B) (ne : B.Nonempty)
    (r : ℝ) (x : E d) :
    Tendsto (fun n : ℕ => ∫ z, weight B n (x + r • z) ∂stdGaussian (E d)) atTop
      (𝓝 (mass B r x)) := by
  have hm : MeasurableSet {z | x + r • z ∈ B} :=
    closed.measurableSet.preimage (show Measurable (fun z => x + r • z) by fun_prop)
  unfold mass
  rw [← integral_indicator_one hm]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((weight_bump closed cv ne n).cont.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun _ =>
      (weight_bump closed cv ne n).norm_bound _)
  refine Eventually.of_forall fun z => ?_
  change Tendsto (fun n => weight B n (x + r • z)) atTop (𝓝 _)
  unfold weight
  rw [Set.indicator]
  simp only [mem_ofPred_eq,Pi.one_apply]
  split
  next hz =>
    simp [Metric.infDist_zero_of_mem hz]
  next hz =>
    have v := (closed.notMem_iff_infDist_pos ne).mp hz
    simp_rw [neg_mul]
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos v _))

theorem mass_concave (closed : IsClosed B) (cv : Convex ℝ B)
    (inside : (interior B).Nonempty) {r : ℝ} (hr : 0 < r) :
    ConcaveOn ℝ univ (fun x => log (mass B r x)) := by
  have ne := inside.mono interior_subset
  let f := fun n (x : E d) => ∫ z, weight B n (x + r • z) ∂stdGaussian (E d)
  have bump (n : ℕ) : Bump (f n) := (weight_bump closed cv ne n).gaussian _
  have lim (x) : Tendsto (fun n => log (f n x)) atTop (𝓝 (log (mass B r x))) :=
    (smooth_limit closed cv ne r x).log (mass_pos inside hr x).ne'
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb sum
  rw [smul_eq_mul,smul_eq_mul]
  apply le_of_tendsto_of_tendsto' (((lim x).const_mul a).add ((lim y).const_mul b)) (lim _)
  intro n
  have h := bump n
  have k := log_le_log
    (mul_pos (rpow_pos_of_pos (h.pos x) _) (rpow_pos_of_pos (h.pos y) _)) (h.mix x y ha hb sum)
  rwa [log_mul (rpow_pos_of_pos (h.pos _) _).ne' (rpow_pos_of_pos (h.pos _) _).ne',
    log_rpow (h.pos _),log_rpow (h.pos _)] at k

end BabaiDiameter.LogLog.Bridge
