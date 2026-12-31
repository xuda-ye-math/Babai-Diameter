import BabaiDiameter.LogLog.BridgeAnchor

/-! A trace budget for each positive, regularized differential. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

def GoodDerivative (N : Scale) (ε : ℝ) (A : E d →L[ℝ] E d) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ ∃ T : E d →L[ℝ] E d, T.IsPositive ∧
    LinearMap.trace ℝ (E d) T.toLinearMap ≤ 50000*N.J/log N.R ∧
    ∀ x : E d, A (T x + ε • x) = (1+ε) • T x

def forward : List (ℝ × (E d →L[ℝ] E d)) → (E d →L[ℝ] E d)
  | [] => ContinuousLinearMap.id ℝ (E d)
  | (_,A) :: L => (forward L).comp A

theorem good_derivative {G : Type} [Group G] [Fintype G] (s : Frame G d) {σ ε t : ℝ}
    (adm : s.Admissible σ ε t) :
    GoodDerivative s.N ε (fderiv ℝ (s.B ε t 1) s.w) := by
  rw [s.B_one]
  refine ⟨adm.1.ep, adm.1.e1, s.K.R s.N.c ε t s.w, s.K.R_positive s.N.cp _ adm.1.tp _,
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg adm.1.ep.le (sq_nonneg _))
      (sq_nonneg _))).trans adm.2, ?_⟩
  intro x
  rw [s.K.fderiv_B s.N.cp adm.1.ep adm.1.tp, smul_apply, ContinuousLinearMap.comp_apply,
    ← s.K.H_apply, s.K.A_H s.N.cp adm.1.ep adm.1.tp]

namespace Volume
variable {ε : ℝ} {A T : E d →L[ℝ] E d}

theorem response (he : 0 < ε) (pos : T.IsPositive)
    (eq : ∀ x : E d, A (T x + ε • x) = (1+ε) • T x) (x : E d) :
    ∃ v : E d, T v + ε • v = x ∧ A x = (1+ε) • T v := by
  let H := T + ε • ContinuousLinearMap.id ℝ (E d)
  have h : T (H.inverse x) + ε • H.inverse x = x :=
    (positive_shift_invertible pos he).self_apply_inverse x
  exact ⟨H.inverse x, h, (congrArg A h.symm).trans (eq _)⟩

theorem response_norm (he : 0 < ε) (pos : T.IsPositive)
    (eq : ∀ x : E d, A (T x + ε • x) = (1+ε) • T x) (x : E d) :
    ‖A x‖^2 ≤ (1+ε) * ⟪x,A x⟫ := by
  obtain ⟨v,h,e⟩ := response he pos eq x
  rw [e, ← h, norm_smul, Real.norm_of_nonneg (by positivity),
    real_inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have p := mul_nonneg he.le (pos.inner_nonneg_right v)
  linear_combination (1+ε)^2 * p

end Volume

end BabaiDiameter.LogLog.Bridge
