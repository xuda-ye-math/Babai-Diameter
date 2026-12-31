import BabaiDiameter.LogLog.ScreenBack

/-! Pointwise replacement of the predictors by the back-translated ideal vectors. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open BabaiDiameter.Testing (Scale)
open Real Matrix HS Averaging
open Compare (part readout back effect back_avg effect_dot adj_norm undo score gain score_invariant score_close predictor)
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R B : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I I ℂ} {μ ν : Law G} {k l u y z : G}
  (h : Model (V.sets R) s.ε B M) (d : Shift T μ k R) (unit : γ.frobeniusNorm = 1)
  (cost : γ.opNorm^2 ≤ B) (hu : u ∈ V.sets 1) (hy : y ∈ μ.support)
include h d unit cost hu hy

theorem replacement :
    (M u*back M γ μ k y).frobeniusNorm ≤ 1 ∧
    (readout M γ μ k (y*k*u⁻¹)).frobeniusNorm = (M u*back M γ μ k y).frobeniusNorm ∧
    (M u*back M γ μ k y - readout M γ μ k (y*k*u⁻¹)).frobeniusNorm ≤ 2*s.ε := by
  have in_dom := d.observation u hu y hy
  have valid := h.laws.unitary _ in_dom
  have le := (back_norm (γ := γ) h d hy).le.trans (part_le h d unit)
  have est := d.apply_error h le (back_cost h d hy cost) hu hy
  have exact_mul : M y*(M k*back M γ μ k y) = part M γ μ k := by
    rw [back,undo (h.laws.unitary _ d.key),readout,undo (h.laws.unitary _ (d.sub hy))]
  rw [exact_mul] at est
  refine ⟨(h.laws.act (T.base_dom hu) _).le.trans le,?_,?_⟩
  · rw [h.laws.act (T.base_dom hu),back_norm h d hy,readout,adj_norm valid]
  · rw [← h.laws.act_diff in_dom,readout,undo valid,frobeniusNorm_sub_comm]
    exact est

theorem replace_score (e : Shift T ν l R) (hz : z ∈ ν.support) :
    score γ (back M γ μ k y) (back M γ ν l z) ≤
      score (M u*γ) (readout M γ μ k (y*k*u⁻¹)) (readout M γ ν l (z*l*u⁻¹)) + 24*s.ε := by
  obtain ⟨ab,be,bd⟩ := replacement h d unit cost hu hy
  obtain ⟨ac,ce,cd⟩ := replacement h e unit cost hu hz
  rw [← score_invariant (h.laws.unitary _ (T.base_dom hu)) γ]
  exact score_close ((h.laws.act (T.base_dom hu) _).le.trans unit.le) ab ac be ce bd cd

end BabaiDiameter.LogLog.Screen
