import BabaiDiameter.LogLog.BridgeAnchorVariation

/-! Exact covariance of the family of local maps and their derivatives. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

namespace Frame

omit [Fintype G] in
theorem U_one (x : E d) : s.U 1 x = x := s.orbit.U_one x

omit [Fintype G] in
theorem U_mul (g h : G) (x : E d) : s.U (g*h) x = s.U g (s.U h x) :=
  s.orbit.U_mul g h x

omit [Fintype G] in
theorem U_norm (g : G) : ‖(s.U g).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖s.U g v‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, one_mul]

theorem B_one (ε t : ℝ) : s.B ε t 1 = s.K.B s.N.c ε t := by
  funext x
  rw [B,map_one]
  rfl

theorem B_translate (ε t : ℝ) (g h : G) (x : E d) :
    s.B ε t (g*h) (s.U g x) = s.U g (s.B ε t h x) := by
  have e : (s.U (g*h)).symm (s.U g x) = (s.U h).symm x := by
    apply (s.U (g*h)).injective
    rw [LinearIsometryEquiv.apply_symm_apply,s.U_mul,LinearIsometryEquiv.apply_symm_apply]
  rw [B,e,s.U_mul,B]

theorem B_derivative_translate (adm : s.Admissible σ ε t) (g : G) :
    (fderiv ℝ (s.B ε t g) (s.U g s.w)).comp (s.U g).toContinuousLinearMap =
      (s.U g).toContinuousLinearMap.comp (fderiv ℝ (s.B ε t 1) s.w) := by
  have eq : s.B ε t g ∘ s.U g = s.U g ∘ s.B ε t 1 := by
    funext x
    simpa only [Function.comp_apply, mul_one] using s.B_translate ε t g 1 x
  have left := (s.B_derivative adm g (s.U g s.w)).comp s.w (s.U g).hasFDerivAt
  have right := (s.U g).hasFDerivAt.comp s.w (s.B_derivative adm 1 s.w)
  rw [eq] at left
  exact left.unique right

theorem B_lipschitz (adm : s.Admissible σ ε t) (g : G) (x y : E d) :
    ‖s.B ε t g x - s.B ε t g y‖ ≤ (1+ε*s.N.ξ)*‖x-y‖ := by
  exact (convex_univ : Convex ℝ (univ : Set (E d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (s.B_derivative adm g z).differentiableAt) (fun z _ => s.B_norm adm g z)
    (mem_univ _) (mem_univ _)

end Frame

end BabaiDiameter.LogLog.Bridge
