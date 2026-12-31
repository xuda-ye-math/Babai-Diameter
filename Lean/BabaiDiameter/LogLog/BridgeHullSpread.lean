import BabaiDiameter.LogLog.BridgeLocalClose

/-! Simultaneous displacement control throughout an orbit hull. A
convex interpolation of the generator radii is bounded by the square
root of the affine displacement parameter. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit

variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d)

def boundedPoint := {x : E d | ∃ v : ℝ, ‖x-s.p‖ ≤ v ∧
  v^2 ≤ -2*⟪s.p,x-s.p⟫ ∧ ∀ z, |⟪z,x-s.p⟫| ≤ 2*√(s.ZNoise z)*(v+4*s.ρ)}

private theorem mixed_square {a b r q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (a*r+b*q)^2 ≤ a*r^2+b*q^2 := by
  have e : (a*r+b*q)^2 + a*b*(r-q)^2 = (a+b)*(a*r^2+b*q^2) := by ring
  rw [hab,one_mul] at e
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))).trans_eq e

theorem boundedPoint_convex : Convex ℝ s.boundedPoint := by
  rintro x ⟨r,xr,rq,xb⟩ y ⟨u,yu,uq,yb⟩ a b ha hb hab
  have e : a • x + b • y - s.p = a • (x-s.p) + b • (y-s.p) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  refine ⟨a*r+b*u,?_,?_,?_⟩
  · rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left xr ha) (mul_le_mul_of_nonneg_left yu hb)
  · rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    apply (mixed_square ha hb hab).trans
    linarith only [mul_le_mul_of_nonneg_left rq ha,mul_le_mul_of_nonneg_left uq hb]
  · intro z
    rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    apply (add_le_add (mul_le_mul_of_nonneg_left (xb z) ha)
      (mul_le_mul_of_nonneg_left (yb z) hb)).trans_eq
    linarith only [congrArg (fun c => c*(√(s.ZNoise z)*s.ρ)) hab]

theorem hull_control (into : s.Cover) {r : ℝ} (hr : r ≤ s.L+3*s.T) :
    ∀ x ∈ s.hull r, let h := x-s.p; let q := -2*⟪s.p,h⟫
      ‖h‖^2 ≤ q ∧ ∀ z, |⟪z,h⟫| ≤ 2*√(s.ZNoise z)*(√q+4*s.ρ) := by
  have m : s.hull r ⊆ s.boundedPoint := by
    apply s.hull_min s.boundedPoint_convex
    intro g hg
    refine ⟨‖s.b g‖,le_rfl,?_,s.noise_first into (s.mono hr hg)⟩
    change ‖s.b g‖^2 ≤ -2*⟪s.p,s.b g⟫
    linarith only [s.p_inner g]
  intro x hx h q
  obtain ⟨v,hv,b,c⟩ := m hx
  refine ⟨(pow_le_pow_left₀ (norm_nonneg _) hv 2).trans b,fun z => ?_⟩
  exact (c z).trans (mul_le_mul_of_nonneg_left (add_le_add_left (le_sqrt_of_sq_le b) _)
    (by positivity))

end Orbit

end BabaiDiameter.LogLog.Bridge
