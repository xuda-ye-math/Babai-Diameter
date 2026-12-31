import BabaiDiameter.LogLog.BridgeMoment

/-! Second moments before and after one conditional step. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem gaussian_coord (v : E d) :
    (∫ z, ⟪v,z⟫^2 ∂stdGaussian (E d)) = ‖v‖^2 := by
  have h := covarianceBilin_apply_eq_cov
    (μ:=stdGaussian (E d)) IsGaussian.memLp_two_id v v
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply,real_inner_self_eq_norm_sq,
    covariance_self (Measurable.aemeasurable (by fun_prop)),variance_eq_integral (Measurable.aemeasurable (by fun_prop)),
    integral_inner IsGaussian.integrable_fun_id,integral_id_stdGaussian,inner_zero_right] at h
  simpa only [sub_zero] using h.symm

theorem gaussian_norm : (∫ z, ‖z‖^2 ∂stdGaussian (E d)) = d := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have h : MemLp (fun z => z) 2 (stdGaussian (E d)) := IsGaussian.memLp_two_id
  simp_rw [← e.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => (h.const_inner (𝕜:=ℝ) (e i)).integrable_sq)]
  simp [gaussian_coord,e.norm_eq_one]

namespace Split
variable (c : Split) (s : Region d) (x : E d)

theorem first_L2 : MemLp Prod.fst 2 (c.draws s x) := (s.square c.rp x).comp_fst _

theorem noise_L2 : MemLp Prod.snd 2 (c.draws s x) := by
  have := s.probability c.rp x
  exact (IsGaussian.memLp_two_id (μ:=stdGaussian (E d))).comp_snd _

theorem middle_L2 : MemLp (fun p => c.middle x p.1) 2 (c.draws s x) := by
  have := c.probability s x
  exact (memLp_const x).add (((c.first_L2 s x).sub (memLp_const x)).const_smul c.w)

theorem jump_L2 : MemLp (c.jump x) 2 (c.draws s x) :=
  (c.middle_L2 s x).add ((c.noise_L2 s x).const_smul c.l)

def future (p : E d × E d) := s.mean c.t (c.jump x p)

theorem future_L2 : MemLp (c.future s x) 2 (c.draws s x) := by
  have := c.probability s x
  exact s.shift_L2 (c.jump_L2 s x) c.tp

theorem spread_int : Integrable (fun p => s.spread c.t (c.jump x p)) (c.draws s x) := by
  have := c.probability s x
  exact s.spread_int (c.jump_L2 s x) c.tp

theorem future_sq (a : E d) :
    Integrable (fun p => ‖c.future s x p - a‖^2) (c.draws s x) := by
  have := c.probability s x
  exact ((c.future_L2 s x).sub (memLp_const a)).norm.integrable_sq

theorem future_moment (a : E d) :
    (∫ p, s.moment c.t a (c.jump x p) ∂c.draws s x) = s.moment c.r a x := by
  have := c.probability s x
  have := s.probability c.rp x
  exact c.tower s x (f:=fun y => ‖y-a‖^2) (by fun_prop) (s.moment_measurable c.t a)
    ((s.square c.rp x).sub (memLp_const a)).norm.integrable_sq
    (s.moment_int (c.jump_L2 s x) c.tp a) (fun _ => rfl)

theorem decomposition (a : E d) :
    (∫ p, s.spread c.t (c.jump x p) ∂c.draws s x) +
      (∫ p, ‖c.future s x p - a‖^2 ∂c.draws s x) = s.moment c.r a x := by
  rw [← c.future_moment s x a,← integral_add (c.spread_int s x) (c.future_sq s x a)]
  exact integral_congr_ae (ae_of_all _ fun p => (s.centered c.tp a (c.jump x p)).symm)

theorem noise_variance : (∫ p, ‖p.2‖^2 ∂c.draws s x) = d := by
  have := s.probability c.rp x
  rw [draws,integral_fun_snd (fun y => ‖y‖^2),probReal_univ,one_smul,gaussian_norm]

theorem start_variance :
    (∫ p, ‖p.1-s.mean c.r x‖^2 ∂c.draws s x) = s.spread c.r x := by
  have := s.probability c.rp x
  rw [draws,integral_fun_fst (fun y => ‖y-s.mean c.r x‖^2),probReal_univ,one_smul]
  rfl

end Split

end BabaiDiameter.LogLog.Bridge
