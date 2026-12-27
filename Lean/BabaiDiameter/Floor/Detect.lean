import BabaiDiameter.Floor.Compare
import BabaiDiameter.Floor.Numbers

/-! A positive full-ball minimum detects a large average conjugated coefficient. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Matrix HS Moments
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ}

omit [Group G] [Fintype G] in
theorem detect [One G] {ρ : Matrix I I ℂ} {C : Finset G} {a : ℝ}
    (pos : 0 < a) (h : a ≤ maxCoeff M C ρ) :
    ∃ x ∈ C, x ≠ 1 ∧ a ≤ ‖coefficient M ρ x‖ := by
  by_cases ne : ∃ x ∈ C, x ≠ 1
  · obtain ⟨x,hx,xn,e⟩ := maxCoeff_witness (M := M) (ρ := ρ) ne
    exact ⟨x,hx,xn,h.trans_eq e⟩
  push Not at ne
  rw [maxCoeff_empty ne] at h
  exact (not_lt_of_ge h pos).elim

namespace Tests
variable [DecidableEq I] (T : Tests V s R) (h : LocalModel (V.sets R) s.ε M)
  (unit : γ.frobeniusNorm = 1)
  (lower : exp (1-s.W) ≤ minCoeff M (V.sets 2))
include h unit lower

theorem detect_full :
    ∃ x ∈ V.sets 2, x ≠ 1 ∧ exp (-s.W)+s.ε ≤
      T.data.ν.ex (fun g => ‖coefficient M (γ*γᴴ) (g⁻¹*x*g)‖) := by
  let : Nonempty I := h.dimension
  have sub := T.ν_support.subset.trans T.base_dom
  have mix_unit := h.translate_unit sub unit
  obtain ⟨x,hx,ne,large⟩ := detect (exp_pos _) (lower.trans (minCoeff_le_max (density mix_unit)))
  have err := h.translate_coeff unit (T.diff_dom hx) sub (by
    intro g hg
    rw [T.ν_support] at hg
    exact ⟨V.mono (by linarith only [T.outer] : 1+2 ≤ R)
      (V.diff zero_le_one (by norm_num : (0:ℝ) ≤ 2) hg hx),
      V.mono (by linarith only [T.outer] : 4 ≤ R) (conj_mem hx hg)⟩)
  refine ⟨x,hx,ne,?_⟩
  have e := large.trans ((norm_le_norm_sub_add _ _).trans
    (add_le_add err (cx_norm _ _)))
  linarith only [s.floor_gap,e]

end Tests
end BabaiDiameter.Testing
