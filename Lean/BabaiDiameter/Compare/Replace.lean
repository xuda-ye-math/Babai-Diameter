import BabaiDiameter.Compare.Back

/-! Pointwise replacement of the predictors by the back-translated ideal vectors. -/
set_option autoImplicit false
namespace BabaiDiameter.Compare
open Matrix HS Averaging Testing
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {μ ν : Law G} {k l u y z : G}
  (h : LocalModel (V.sets R) s.ε M) (d : Shift T μ k) (unit : γ.frobeniusNorm = 1)
  (hu : u ∈ V.sets 1) (hy : y ∈ μ.support)
include h d unit hu hy

theorem replacement :
    (M u*back M γ μ k y).frobeniusNorm ≤ 1 ∧
    (readout M γ μ k (y*k*u⁻¹)).frobeniusNorm = (M u*back M γ μ k y).frobeniusNorm ∧
    (M u*back M γ μ k y - readout M γ μ k (y*k*u⁻¹)).frobeniusNorm ≤ 2*s.ε := by
  have in_dom := d.observation u hu y hy
  have valid := h.unitary _ in_dom
  have le := (back_norm (γ := γ) h d hy).le.trans (part_le h d unit)
  have est := d.apply_error h le hu hy
  have exact_mul : M y*(M k*back M γ μ k y) = part M γ μ k := by
    rw [back,undo (h.unitary _ d.key),readout,undo (h.unitary _ (d.sub hy))]
  rw [exact_mul] at est
  refine ⟨(h.act (T.base_dom hu) _).le.trans le,?_,?_⟩
  · rw [h.act (T.base_dom hu),back_norm h d hy,readout,adj_norm valid]
  · rw [← h.act_diff in_dom,readout,undo valid,frobeniusNorm_sub_comm]
    exact est

theorem replace_score (e : Shift T ν l) (hz : z ∈ ν.support) :
    score γ (back M γ μ k y) (back M γ ν l z) ≤
      score (M u*γ) (readout M γ μ k (y*k*u⁻¹)) (readout M γ ν l (z*l*u⁻¹)) + 24*s.ε := by
  obtain ⟨ab,be,bd⟩ := replacement h d unit hu hy
  obtain ⟨ac,ce,cd⟩ := replacement h e unit hu hz
  rw [← score_invariant (h.unitary _ (T.base_dom hu)) γ]
  exact score_close ((h.act (T.base_dom hu) _).le.trans unit.le) ab ac be ce bd cd

end BabaiDiameter.Compare
