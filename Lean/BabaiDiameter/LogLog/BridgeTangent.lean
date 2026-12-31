import BabaiDiameter.LogLog.BridgeLaw

/-! Tangent inequalities for translated mass. The lower bound follows
from the centered Laplace transform. Concavity at an extrapolated point
gives the upper bound with the same linear part. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Region

variable {d : ℕ} (s : Region d) {r : ℝ}

def potential (r : ℝ) (x : E d) : ℝ := r^2 * log (mass s.carrier r x)

theorem laplace_lower (hr : 0 < r) (x v : E d) :
    1 ≤ ∫ y, exp ⟪v,y-s.mean r x⟫ ∂s.law r x := by
  have := s.probability hr x
  have hi : Integrable (fun y => y-s.mean r x) (s.law r x) :=
    (s.int hr x).sub (integrable_const _)
  have hj := hi.const_inner (𝕜:=ℝ) v
  have h := integral_mono (hj.add (integrable_const (1:ℝ)))
    (s.int_exp hr x v (s.mean r x)) (fun _ => add_one_le_exp _)
  simp only [Pi.add_apply] at h
  rw [integral_add hj (integrable_const _),integral_inner hi,
    integral_sub (s.int hr x) (integrable_const _)] at h
  simpa only [mean,integral_const,probReal_univ,one_smul,sub_self,inner_zero_right,zero_add] using h

theorem lower (hr : 0 < r) (x y : E d) :
    s.potential r x + ⟪s.mean r x - x,y-x⟫ - ‖y-x‖^2/2 ≤ s.potential r y := by
  let v := (r^2)⁻¹ • (y-x)
  have k := log_le_log zero_lt_one (s.laplace_lower hr x v)
  have eq : x + r^2 • v = y := by
    unfold v
    rw [smul_inv_smul₀ (by positivity),add_sub_cancel]
  rw [s.laplace,eq,log_one,log_mul (inv_pos.mpr (mass_pos s.inside hr _)).ne'
    (mul_pos (exp_pos _) (mass_pos s.inside hr _)).ne',log_inv,
    log_mul (exp_pos _).ne' (mass_pos s.inside hr _).ne',log_exp] at k
  have e : r^2 * (⟪v,x-s.mean r x⟫ + r^2 * ‖v‖^2/2) =
      -⟪s.mean r x-x,y-x⟫ + ‖y-x‖^2/2 := by
    rw [← neg_sub (s.mean r x) x,inner_neg_right,real_inner_comm (s.mean r x - x) v]
    unfold v
    rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  unfold potential
  linarith only [e,mul_nonneg (sq_nonneg r) k]

theorem upper (hr : 0 < r) (x y : E d) :
    s.potential r y ≤ s.potential r x + ⟪s.mean r x-x,y-x⟫ := by
  have approx (t : ℝ) (ht : 0 < t) :
      s.potential r y ≤ s.potential r x + ⟪s.mean r x-x,y-x⟫ + t * (‖y-x‖^2/2) := by
    let z := x - t • (y-x)
    have p : 0 < 1+t := by linarith
    have eq : (t/(1+t)) • y + (1/(1+t)) • z = x := by
      apply (smul_right_injective _ p.ne')
      dsimp only [z]
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
      module
    have e : t*s.potential r y + s.potential r z ≤ (1+t)*s.potential r x := by
      have h := (mass_concave s.closed s.cv s.inside hr).2 (mem_univ y) (mem_univ z)
        (div_nonneg ht.le p.le) (one_div_pos.mpr p).le
        (by rw [← add_div,add_comm t,div_self p.ne'])
      dsimp only at h
      rw [eq,smul_eq_mul,smul_eq_mul] at h
      field_simp at h
      unfold potential
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r)]
    have l := s.lower hr x z
    rw [show z-x = -(t • (y-x)) by unfold z; abel,
      inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_of_nonneg ht.le] at l
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [l,e]
  have hlim : Tendsto (fun t : ℝ => s.potential r x + ⟪s.mean r x-x,y-x⟫ + t * (‖y-x‖^2/2))
      (𝓝[>] 0) (𝓝 (s.potential r x + ⟪s.mean r x-x,y-x⟫)) := by
    have h : Continuous (fun t : ℝ => s.potential r x + ⟪s.mean r x-x,y-x⟫ + t * (‖y-x‖^2/2)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa only [zero_mul,add_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (h.tendsto 0)
  exact ge_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin (fun t ht => approx t ht))

/-- Uniform exponential moment bound around the actual conditional mean. -/
theorem centered_mgf (hr : 0 < r) (x v : E d) :
    (∫ y, exp ⟪v,y-s.mean r x⟫ ∂s.law r x) ≤ exp (r^2 * ‖v‖^2/2) := by
  have a := s.upper hr x (x+r^2 • v)
  unfold potential at a
  rw [add_sub_cancel_left,real_inner_smul_right,
    real_inner_comm v (s.mean r x - x),← neg_sub x (s.mean r x),inner_neg_right] at a
  rw [s.laplace,← log_le_log_iff (mul_pos (inv_pos.mpr (mass_pos s.inside hr _))
    (mul_pos (exp_pos _) (mass_pos s.inside hr _))) (exp_pos _),
    log_mul (inv_pos.mpr (mass_pos s.inside hr _)).ne'
      (mul_pos (exp_pos _) (mass_pos s.inside hr _)).ne',
    log_inv,log_mul (exp_pos _).ne' (mass_pos s.inside hr _).ne',log_exp,log_exp]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  linarith only [a]

def primitive (r : ℝ) (x : E d) : ℝ := s.potential r x + ‖x‖^2/2

private theorem tangent_delta (r : ℝ) (x y : E d) :
    s.primitive r y - s.primitive r x - ⟪s.mean r x,y-x⟫ =
      s.potential r y - (s.potential r x + ⟪s.mean r x-x,y-x⟫) + ‖y-x‖^2/2 := by
  unfold primitive
  rw [inner_sub_left,inner_sub_right x,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    real_inner_comm y x]
  ring

theorem tangent (hr : 0 < r) (x y : E d) :
    0 ≤ s.primitive r y - s.primitive r x - ⟪s.mean r x,y-x⟫ ∧
    s.primitive r y - s.primitive r x - ⟪s.mean r x,y-x⟫ ≤ ‖y-x‖^2/2 := by
  rw [s.tangent_delta]
  constructor
  · linarith only [s.lower hr x y]
  · linarith only [s.upper hr x y]

theorem improved (hr : 0 < r) (x y : E d) :
    ‖s.mean r x-s.mean r y‖^2/2 ≤ s.primitive r y - s.primitive r x - ⟪s.mean r x,y-x⟫ := by
  let z := y + (s.mean r x-s.mean r y)
  have a := (s.tangent hr x z).1
  have b := (s.tangent hr y z).2
  have eq : z-y = s.mean r x-s.mean r y := add_sub_cancel_left _ _
  rw [eq] at b
  rw [show z-x = (y-x)+(s.mean r x-s.mean r y) by unfold z; abel,inner_add_right] at a
  have c := real_inner_self_eq_norm_sq (s.mean r x-s.mean r y)
  rw [inner_sub_left] at c
  linarith only [a,b,c]

theorem firm (hr : 0 < r) (x y : E d) :
    ‖s.mean r x-s.mean r y‖^2 ≤ ⟪s.mean r x-s.mean r y,x-y⟫ := by
  have a := s.improved hr x y
  have b := s.improved hr y x
  rw [norm_sub_rev] at b
  rw [← neg_sub x y,inner_neg_right] at a
  rw [inner_sub_left]
  linarith only [a,b]

theorem contraction (hr : 0 < r) (x y : E d) : ‖s.mean r x-s.mean r y‖ ≤ ‖x-y‖ := by
  by_cases h : s.mean r x - s.mean r y = 0
  · rw [h,norm_zero]; exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp
  rw [← sq]
  exact (s.firm hr x y).trans (real_inner_le_norm _ _)

theorem lipschitz (hr : 0 < r) : LipschitzWith 1 (s.mean r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [dist_eq_norm] using s.contraction hr x y

end Region

end BabaiDiameter.LogLog.Bridge
