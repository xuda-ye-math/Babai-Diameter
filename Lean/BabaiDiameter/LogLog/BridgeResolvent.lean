import BabaiDiameter.LogLog.BridgeSolve

/-! Inverting a positive differential after a strictly positive shift. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem positive_shift_invertible {T : E d →L[ℝ] E d} (h : T.IsPositive)
    {ε : ℝ} (he : 0 < ε) :
    (T + ε • ContinuousLinearMap.id ℝ (E d)).IsInvertible := by
  let H := T + ε • ContinuousLinearMap.id ℝ (E d)
  have inj : Function.Injective H.toLinearMap := by
    intro u v eq
    have z : H (u-v) = 0 := (map_sub H _ _).trans (sub_eq_zero.mpr eq)
    have a : ε * ‖u-v‖ ≤ ‖H (u-v)‖ := shift_norm_lower (h.inner_nonneg_right _) ε
    rw [z,norm_zero] at a
    by_contra ne
    exact (mul_pos he (norm_sub_pos_iff.mpr ne)).not_ge a
  have bij : Function.Bijective H.toLinearMap := ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap bij).toContinuousLinearEquiv,rfl⟩

namespace Body
variable (K : Body d) {c ε t : ℝ}

def R (c ε t : ℝ) (x : E d) := K.D c t (K.solve c ε t x)
def H (c ε t : ℝ) (x : E d) := K.R c ε t x + ε • ContinuousLinearMap.id ℝ (E d)
def A (c ε t : ℝ) (x : E d) := (K.H c ε t x).inverse

theorem R_positive (hc : 0 < c) (ε : ℝ) (ht : 0 < t) (x : E d) :
    (K.R c ε t x).IsPositive := K.D_positive hc ht _

theorem R_norm (hc : 0 ≤ c) (ε t : ℝ) (x : E d) :
    ‖K.R c ε t x‖ ≤ c := K.D_norm hc t _

theorem H_apply (c ε t : ℝ) (x v : E d) :
    K.H c ε t x v = K.R c ε t x v + ε • v := rfl

theorem H_invertible (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x : E d) :
    (K.H c ε t x).IsInvertible := positive_shift_invertible (K.R_positive hc ε ht x) he

theorem H_A (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x v : E d) :
    K.H c ε t x (K.A c ε t x v) = v :=
  (K.H_invertible hc he ht x).self_apply_inverse v

theorem A_H (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x v : E d) :
    K.A c ε t x (K.H c ε t x v) = v :=
  (K.H_invertible hc he ht x).inverse_apply_self v

theorem R_A (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x v : E d) :
    K.R c ε t x (K.A c ε t x v) = v - ε • K.A c ε t x v :=
  eq_sub_of_add_eq (K.H_A hc he ht x v)

theorem A_norm (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x : E d) :
    ‖K.A c ε t x‖ ≤ ε⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr he.le)
  intro v
  rw [le_inv_mul_iff₀ he]
  exact (shift_norm_lower ((K.R_positive hc ε ht x).inner_nonneg_right _) ε).trans_eq
    (congrArg norm (K.H_A hc he ht x v))

end Body

end BabaiDiameter.LogLog.Bridge
