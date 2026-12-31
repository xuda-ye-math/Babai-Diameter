import BabaiDiameter.LogLog.BridgeMinimumTime

/-! Expected gain over a specified point of the body, and bounds for
changing the target of the regularized potential. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {c ε ρ : ℝ} {w p : E d}

def gainAt (c : ℝ) (p y : E d) := K.phi c y - (⟪y,p⟫ - ‖p‖^2/(2*c))

theorem gainAt_nonneg (hc : 0 < c) (hp : p ∈ K.carrier) (y : E d) :
    0 ≤ K.gainAt c p y := sub_nonneg.mpr (K.phi_max hc y hp)

theorem gainAt_average (c t : ℝ) (p x : E d) :
    Integrable (fun z => K.gainAt c p (x+√t • z)) (stdGaussian (E d)) ∧
      (∫ z, K.gainAt c p (x+√t • z) ∂stdGaussian (E d)) = K.P c t p x := by
  have i : Integrable (fun z => x+√t • z) (stdGaussian (E d)) :=
    (affine_L2 x √t).integrable (by norm_num)
  have j := i.inner_const (𝕜:=ℝ) p
  have k := K.phi_int c (affine_L2 x √t)
  have e : (∫ z, x+√t • z ∂stdGaussian (E d)) = x := by
    exact (free_integral (f:=fun y => y) (by fun_prop) √t x).symm.trans (free_mean √t x)
  refine ⟨k.sub (j.sub (integrable_const _)),?_⟩
  unfold gainAt P energy
  rw [integral_sub k (j.sub' (integrable_const _)),integral_sub j (integrable_const _),
    integral_const,probReal_univ,one_smul,sub_sub_eq_add_sub]
  simp_rw [real_inner_comm p,integral_inner i,e]
  ring

theorem P_nonneg (hc : 0 < c) (hp : p ∈ K.carrier) (t : ℝ) (x : E d) :
    0 ≤ K.P c t p x := by
  rw [← (K.gainAt_average c t p x).2]
  exact integral_nonneg fun _ => K.gainAt_nonneg hc hp _

theorem P_change (hc : 0 < c) (t : ℝ) (w p y : E d) :
    K.P c t w y - K.P c t p y =
      ⟪y-w,p-w⟫ + ((c-1)/c)*⟪w,p-w⟫ - ‖p-w‖^2/(2*c) := by
  unfold P
  rw [inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real,
    real_inner_self_eq_norm_sq,real_inner_comm w p]
  field_simp
  ring

private theorem inner_change (he : 0 < ε) (hp : ‖p-w‖ ≤ ρ) (y : E d) :
    |⟪y-w,p-w⟫| ≤ ε * ‖y-w‖^2/4 + ρ^2/ε := by
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
  field_simp
  linarith only [sq_nonneg (ε * ‖y-w‖ - 2*ρ)]

theorem P_change_bound (h1 : 1 ≤ c) (he : 0 < ε) (e1 : ε ≤ 1) (hp : ‖p-w‖ ≤ ρ)
    (angle : |⟪w,p-w⟫| ≤ ρ^2/2) (t : ℝ) (y : E d) :
    |K.P c t w y - K.P c t p y| ≤ ε * ‖y-w‖^2/4 + 2*ρ^2/ε := by
  have hc : 0 < c := by linarith
  have a : |((c-1)/c)*⟪w,p-w⟫| ≤ ρ^2/2 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) hc.le)]
    apply le_trans _ angle
    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [div_le_iff₀ hc]; linarith)
  have b : ‖p-w‖^2/(2*c) ≤ ρ^2/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*c)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2,
      mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)]
  have g : ρ^2 ≤ ρ^2/ε := (le_div_iff₀ he).mpr (mul_le_of_le_one_right (sq_nonneg _) e1)
  have l := inner_change he hp y
  rw [K.P_change hc,abs_le,mul_div_assoc 2 (ρ^2) ε]
  rw [abs_le] at a l
  constructor <;> linarith only [a.1,a.2,b,g,l.1,l.2,sq_nonneg ρ,
    show 0 ≤ ‖p-w‖^2/(2*c) by positivity]

end Body

end BabaiDiameter.LogLog.Bridge
