import BabaiDiameter.LogLog.BridgeNoiseTail

/-! Half-space comparisons for the shifted Gaussian observation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit

variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d)

theorem region_closed (r : ℝ) : IsClosed (s.region r) := by
  have e : s.region r = ⋂ g ∈ s.A r, {z | ⟪z,s.b g⟫ ≤ s.a*(‖s.b g‖^2+s.Λ)} := by
    ext z
    simp only [region,mem_ofPred_eq,mem_iInter]
  rw [e]
  exact isClosed_biInter fun _ _ => isClosed_le (by fun_prop) continuous_const

theorem region_convex (r : ℝ) : Convex ℝ (s.region r) := by
  intro x hx y hy a b ha hb hab g hg
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hx g hg) ha)
    (mul_le_mul_of_nonneg_left (hy g hg) hb)).trans_eq
  rw [← add_mul,hab,one_mul]

theorem region_inside (r : ℝ) : (0:E d) ∈ interior (s.region r) := by
  have ap := s.ap
  have lp := s.Λp
  have b : 0 < s.a * s.Λ / (|r|+1) := by positivity
  apply interior_maximal _ Metric.isOpen_ball (Metric.mem_ball_self b)
  intro x hx g hg
  rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ (by positivity : 0 < |r|+1)] at hx
  have h : ‖s.b g‖ ≤ |r|+1 := by
    exact (show ‖s.b g‖ ≤ r from hg).trans (by linarith only [le_abs_self r])
  apply (real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg x)).trans
  linarith only [hx,mul_nonneg ap.le (sq_nonneg ‖s.b g‖)]

theorem dilate_region (r τ : ℝ) :
    dilate (s.region r) τ =
      {z | ∀ g ∈ s.A r, ⟪z,s.b g⟫ ≤ exp τ * s.a * (‖s.b g‖^2+s.Λ)} := by
  ext z
  simp only [dilate,region,mem_ofPred_eq,real_inner_smul_left,exp_neg,
    inv_mul_le_iff₀ (exp_pos _),mul_assoc]

def offset (g : G) := (2*s.a) • s.b g

def score (g : G) (z : E d) := 2*s.a * (⟪z,s.b g⟫ - s.a * ‖s.b g‖^2)

def rotated (g : G) (z : E d) := (s.U g).symm (z-s.offset g)

theorem score_one (z : E d) : s.score 1 z = 0 := by simp [score,s.b_one]

theorem tilt_score (g : G) (z : E d) : tilt (s.offset g) z = exp (s.score g z) := by
  unfold tilt offset score
  rw [real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm (s.b g) z]
  congr 1
  ring

theorem score_mul (k g : G) (z : E d) :
    s.score (k*g) z - s.score k z = s.score g (s.rotated k z) := by
  have r : ⟪s.rotated k z,s.b g⟫ =
      ⟪z,s.U k (s.b g)⟫ - 2*s.a * ⟪s.b k,s.U k (s.b g)⟫ := by
    unfold rotated offset
    rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,inner_sub_left,
      real_inner_smul_left]
  unfold score
  rw [r,s.b_mul,inner_add_right,norm_add_sq_real,LinearIsometryEquiv.norm_map]
  ring

theorem region_score (r : ℝ) (z : E d) :
    z ∈ s.region r ↔ ∀ g ∈ s.A r, s.score g z ≤ 2*s.a^2*s.Λ := by
  have h := mul_pos (by norm_num : (0:ℝ) < 2) s.ap
  unfold region score
  simp only [mem_ofPred_eq]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  rw [show 2*s.a^2*s.Λ = 2*s.a*(s.a*s.Λ) by ring,mul_le_mul_iff_right₀ h]
  constructor <;> intro a <;> linarith only [a]

end Orbit

end BabaiDiameter.LogLog.Bridge
