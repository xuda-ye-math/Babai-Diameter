import BabaiDiameter.LogLog.BridgeSlope

/-! Joint minimization of a translated dilation objective. Continuous
positive upper approximations of Gaussian mass give lower semicontinuity. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

def penalty (t : ℝ) := exp (-t/100)

theorem penalty_pos (t : ℝ) : 0 < penalty t := exp_pos _

theorem penalty_anti : Antitone penalty :=
  fun _ _ h => exp_le_exp.mpr (by linarith)

theorem penalty_le_one {t : ℝ} (ht : 0 ≤ t) : penalty t ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

namespace Region

variable (s : Region d)

theorem volume_scale (t : ℝ) (u : E d) :
    s.volumeAt t u = mass s.carrier (exp (-t)) (exp (-t) • u) := by
  simp only [volumeAt,mass,stretch,dilate,one_smul,mem_ofPred_eq,smul_add]

private def smooth (n : ℕ) (p : ℝ × E d) :=
  ∫ z, weight s.carrier n (exp (-p.1) • p.2 + exp (-p.1) • z) ∂stdGaussian (E d)

private theorem smoothed (n : ℕ) : Bump (weight s.carrier n) :=
  weight_bump s.closed s.cv (s.inside.mono interior_subset) n

private theorem smooth_limit_at (p : ℝ × E d) :
    Tendsto (fun n => s.smooth n p) atTop (𝓝 (s.volumeAt p.1 p.2)) := by
  rw [s.volume_scale]
  exact smooth_limit s.closed s.cv (s.inside.mono interior_subset) _ _

private theorem smooth_cont (n : ℕ) : Continuous (s.smooth n) := by
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ)) _ _ (integrable_const _) _
  · exact fun _ => ((s.smoothed n).cont.comp (by fun_prop)).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => (s.smoothed n).norm_bound _
  · exact ae_of_all _ fun _ => (s.smoothed n).cont.comp (by fun_prop)

private theorem smooth_major (n : ℕ) (p : ℝ × E d) :
    s.volumeAt p.1 p.2 ≤ s.smooth n p := by
  have anti : Antitone (fun n => s.smooth n p) := by
    intro i j le
    refine integral_mono ((s.smoothed j).int (by fun_prop))
      ((s.smoothed i).int (by fun_prop)) (fun z => ?_)
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr le)) (sq_nonneg _)
  exact anti.le_of_tendsto (s.smooth_limit_at p) n

theorem lower_profile : LowerSemicontinuous (fun p : ℝ × E d => -s.profile p.1 p.2) := by
  intro p b hb
  have lim := ((s.smooth_limit_at p).log (s.vol_pos _ _).ne').neg
  obtain ⟨n,hn⟩ := (lim.eventually (lt_mem_nhds hb)).exists
  have hc := ((s.smooth_cont n).log (fun q =>
    ((s.vol_pos q.1 q.2).trans_le (s.smooth_major n q)).ne')).neg
  filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds hn)] with q hq
  exact hq.trans_le (neg_le_neg (log_le_log (s.vol_pos q.1 q.2) (s.smooth_major n q)))

def objective (k : ℝ) (p : ℝ × E d) :=
  -s.profile p.1 p.2 + penalty p.1 * ‖p.2‖^2/2 + k*p.1

theorem lower_objective (k : ℝ) : LowerSemicontinuous (s.objective k) := by
  refine (s.lower_profile.add (Continuous.lowerSemicontinuous ?_)).add
    (Continuous.lowerSemicontinuous ?_)
  · unfold penalty
    fun_prop
  · fun_prop

theorem basic_cost (k t : ℝ) (u : E d) :
    penalty t * ‖u‖^2/2 + k*t ≤ s.objective k (t,u) := by
  unfold objective
  dsimp only
  linarith only [s.profile_le t u]

theorem trial {J : ℝ} (k : ℝ)
    (h : exp (-2*J) ≤ (stdGaussian (E d)).real s.carrier) : s.objective k (0,0) ≤ 2*J := by
  have v := log_le_log (exp_pos _) h
  rw [log_exp] at v
  simp only [objective,profile,s.vol_origin,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,zero_div,add_zero]
  linarith only [v]

theorem minimizer {J L k : ℝ} (jp : 0 < J) (lp : 0 < L) (price : 2*J < k*L)
    (h : exp (-2*J) ≤ (stdGaussian (E d)).real s.carrier) :
    ∃ (t : ℝ) (u : E d), 0 ≤ t ∧ t < L ∧
      ∀ v ∈ Icc (0:ℝ) L, ∀ z : E d, s.objective k (t,u) ≤ s.objective k (v,z) := by
  have kp : 0 < k := pos_of_mul_pos_left (lt_trans (by positivity) price) lp.le
  let radius := √(4*J/penalty L)
  let D := Icc (0:ℝ) L ×ˢ Metric.closedBall (0 : E d) radius
  have zero : ((0,0) : ℝ × E d) ∈ D := ⟨⟨le_rfl,lp.le⟩,Metric.mem_closedBall_self (sqrt_nonneg _)⟩
  obtain ⟨⟨t,u⟩,mem,low⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨_,zero⟩
    (show IsCompact D from isCompact_Icc.prod (isCompact_closedBall _ _))
    ((s.lower_objective k).lowerSemicontinuousOn _)
  have m := isMinOn_iff.mp low
  have val := (m (0,0) zero).trans (s.trial k h)
  have ft : k*t ≤ 2*J := by
    have p := mul_nonneg (penalty_pos t).le (sq_nonneg ‖u‖)
    linarith only [val,p,s.basic_cost k t u]
  refine ⟨t,u,mem.1.1,(mul_lt_mul_iff_right₀ kp).mp (ft.trans_lt price),?_⟩
  intro v hv z
  by_cases small : s.objective k (v,z) ≤ 2*J
  · have b : ‖z‖^2 ≤ 4*J/penalty L := by
      rw [le_div_iff₀ (penalty_pos _)]
      linarith only [mul_le_mul_of_nonneg_right (penalty_anti hv.2) (sq_nonneg ‖z‖),
        mul_nonneg kp.le hv.1,small,s.basic_cost k v z]
    apply m (v,z)
    exact ⟨hv,by simpa only [Metric.mem_closedBall,dist_zero_right] using le_sqrt_of_sq_le b⟩
  · exact val.trans (not_le.mp small).le

end Region

end BabaiDiameter.LogLog.Bridge
