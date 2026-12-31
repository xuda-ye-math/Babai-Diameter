import BabaiDiameter.LogLog.BridgeInterval

/-! Linear comparison on the orbit hull after dilation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (s : Scale)

theorem factor_pos : 0 < s.ξ/(4*s.c) :=
  div_pos s.ξp (mul_pos (by norm_num) s.cp)

theorem factor_small : s.ξ/(4*s.c) ≤ 1 := by
  rw [div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) s.cp)]
  linarith only [s.ξ1,s.c1]

theorem factor_twice : (s.c-1)/s.c = 4 * (s.ξ/(4*s.c)) := by
  rw [show s.c-1 = s.ξ by simp [c]]
  have := s.cp
  field_simp

theorem gain_le {τ b x q : ℝ} (hq : 0 ≤ q) (hb : 2*b = -q)
    (hx : x ≤ exp τ * s.a * (q+s.Λ)) :
    s.sigma τ * x + ((s.c-1)/s.c)*b ≤ s.Λ := by
  have a := mul_le_mul_of_nonneg_left hx (s.sigma_pos τ).le
  rw [← mul_assoc,s.sigma_balance] at a
  rw [s.factor_twice]
  linarith only [a,mul_nonneg s.factor_pos.le hq,congrArg (fun y => (s.ξ/(4*s.c))*y) hb,
    mul_le_mul_of_nonneg_right s.factor_small s.Λp.le]

end Scale

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d)

theorem trial_comparison {τ : ℝ} (lo : 0 ≤ τ) (hi : τ ≤ log s.N.R)
    (z : E d) (hz : z ∈ dilate (s.orbit.region s.N.L) τ) :
    ∀ q ∈ s.K.carrier,
      s.N.sigma τ*⟪z,q-s.orbit.p⟫ + ((s.N.c-1)/s.N.c)*⟪s.orbit.p,q-s.orbit.p⟫ ≤
        s.N.sigma τ ^ 2 * (s.N.J/log s.N.R) := by
  rw [s.orbit.dilate_region] at hz
  let p := s.orbit.p
  let f (x : E d) := s.N.sigma τ*⟪z,x-p⟫ + ((s.N.c-1)/s.N.c)*⟪p,x-p⟫
  have cv : Convex ℝ {x | f x ≤ s.N.Λ} := by
    intro x hx y hy a b ha hb hab
    have e : f (a • x+b • y) = a*f x + b*f y := by
      unfold f
      rw [show a • x+b • y-p = a • (x-p)+b • (y-p) by
        rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]]
      simp only [inner_add_right,real_inner_smul_right]
      ring
    change f _ ≤ _
    rw [e]
    apply (add_le_add (mul_le_mul_of_nonneg_left (show f x ≤ s.N.Λ from hx) ha)
      (mul_le_mul_of_nonneg_left (show f y ≤ s.N.Λ from hy) hb)).trans_eq
    rw [← add_mul,hab,one_mul]
  have b : s.K.carrier ⊆ {x | f x ≤ s.N.Λ} := by
    apply s.orbit.hull_min cv
    intro g hg
    exact s.N.gain_le (sq_nonneg _) (s.orbit.p_inner g) (hz g hg)
  intro q hq
  exact (show f q ≤ s.N.Λ from b hq).trans (s.N.variance_budget (s.N.sigma_range lo hi).1)

end Frame

end BabaiDiameter.LogLog.Bridge
