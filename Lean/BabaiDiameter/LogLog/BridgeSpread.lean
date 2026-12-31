import BabaiDiameter.LogLog.BridgeAverage

/-! A pointwise displacement estimate for a projected sample. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {p : E d} {c t ξ ρ : ℝ}

theorem projection_test (hp : p ∈ K.carrier) (c r : ℝ) (y z : E d) :
    let h := K.V c (y+r • z)-p
    ‖h‖^2 - (c-1) * ⟪p,h⟫ ≤ c * ⟪y-p,h⟫ + c*r*⟪z,h⟫ := by
  intro h
  have b : ⟪c • (y+r • z)-K.V c (y+r • z),p-K.V c (y+r • z)⟫ ≤ 0 :=
    K.proj_ineq _ _ hp
  have a : 0 ≤ ⟪c • (y+r • z)-(p+h),h⟫ := by
    rw [show p+h = K.V c (y+r • z) from add_sub_cancel _ _]
    rw [← neg_sub (K.V c (y+r • z)) p,inner_neg_right,neg_nonpos] at b
    exact b
  rw [inner_sub_left,real_inner_smul_left,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq] at a
  rw [inner_sub_left]
  linarith only [a]

private theorem spread_algebra {q M u : ℝ} (hr : 0 ≤ ρ) (hx : 0 < ξ)
    (hc : 0 < c) (hu : 0 ≤ u) (b : ξ*q/2 ≤ c*u*√q + 2*c*√M*(√q+4*ρ)) :
    √q ≤ ρ + 2*c/ξ * (u + 10*√M) := by
  by_cases h : √q ≤ ρ
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have gt := lt_of_not_ge h
  have qpos : 0 < √q := hr.trans_lt gt
  have j := mul_le_mul_of_nonneg_left (show √q+4*ρ ≤ 5*√q by linarith only [gt])
    (show 0 ≤ 2*c*√M by positivity)
  apply le_trans _ (le_add_of_nonneg_left hr)
  rw [div_mul_eq_mul_div,le_div_iff₀ hx]
  apply (mul_le_mul_iff_left₀ qpos).mp
  have sq := sq_sqrt (sqrt_pos.mp qpos).le
  linarith only [b,j,congrArg (fun a => ξ*a) sq]

theorem spread (hp : p ∈ K.carrier) (hr : 0 ≤ ρ) (hx : 0 < ξ)
    (hc : c = 1+ξ) (ht : 0 < t) {W : E d → ℝ} (hw : ∀ z, 0 ≤ W z)
    (control : ∀ x ∈ K.carrier, let h := x-p; let q := -2*⟪p,h⟫
      ‖h‖^2 ≤ q ∧ ∀ z, |⟪z,h⟫| ≤ 2*√(W z)*(√q+4*ρ)) (y z : E d) :
    let h := K.V c (y+√t • z)-p
    let q := -2*⟪p,h⟫
    ‖h‖ ≤ √q ∧ |⟪z,h⟫| ≤ 2*√(W z)*(√q+4*ρ) ∧
    √q ≤ ρ + 2*c/ξ * (‖y-p‖ + 10*√(t*W z)) := by
  intro h q
  have cp : 0 < c := by linarith only [hc,hx]
  have a : ‖h‖^2 ≤ q ∧ ∀ v, |⟪v,h⟫| ≤ 2*√(W v)*(√q+4*ρ) :=
    control _ (K.V_mem c _)
  have nh := le_sqrt_of_sq_le a.1
  refine ⟨nh,a.2 z,spread_algebra hr hx cp (norm_nonneg _) ?_⟩
  have k : ‖h‖^2 - (c-1)*⟪p,h⟫ ≤ c*⟪y-p,h⟫ + c*√t*⟪z,h⟫ :=
    K.projection_test hp c √t y z
  rw [show c-1 = ξ by linarith only [hc]] at k
  have m := (real_inner_le_norm (y-p) h).trans
    (mul_le_mul_of_nonneg_left nh (norm_nonneg _))
  have n := (le_abs_self _).trans (a.2 z)
  rw [sqrt_mul' t (hw z)]
  have eq : q = -2*⟪p,h⟫ := rfl
  linarith only [k,mul_le_mul_of_nonneg_left m cp.le,
    mul_le_mul_of_nonneg_left n (mul_pos cp (sqrt_pos.mpr ht)).le,sq_nonneg ‖h‖,
    congrArg (fun a => ξ*a) eq]

end Body

end BabaiDiameter.LogLog.Bridge
