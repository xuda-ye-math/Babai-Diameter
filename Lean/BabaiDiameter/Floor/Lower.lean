import BabaiDiameter.Floor.Detect

/-! Jensen on the two original samples avoids extracting a subfamily of conjugates. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Tests
open Real Matrix HS Moments Posterior
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ}
  (h : LocalModel (V.sets R) s.ε M) (unit : γ.frobeniusNorm = 1)
include h unit

omit [Fintype G] in
theorem one_draw {x u : G} (hx : x ∈ V.sets 2) (hu : u ∈ V.sets 1)
    (large : exp (-s.W)+s.ε ≤ T.data.ν.ex (fun g => ‖coefficient M (γ*γᴴ) (g⁻¹*x*g)‖)) :
    exp (-s.W)^(4*s.n) ≤ T.data.ν.ex
      (fun g => ‖pair (M u*γ) (M (u*(g⁻¹*x*g))*γ)‖^(4*s.n)) := by
  let f := fun g => ‖pair (M u*γ) (M (u*(g⁻¹*x*g))*γ)‖
  have point (g : G) (hg : g ∈ T.data.ν.support) :
      ‖coefficient M (γ*γᴴ) (g⁻¹*x*g)‖ ≤ f g + s.ε := by
    rw [T.ν_support] at hg
    have e := h.act_pair (T.base_dom hu) (T.five_dom (five_mem hx hg hu))
      (by rw [inv_mul_cancel_left]; exact V.mono (by linarith only [T.outer] : 4 ≤ R) (conj_mem hx hg)) unit
    rw [inv_mul_cancel_left] at e
    exact (norm_le_insert _ _).trans (add_le_add le_rfl e)
  have le := large.trans (T.data.ν.ex_mono_support point)
  rw [Law.ex_add,Law.ex_const] at le
  exact (pow_le_pow_left₀ (exp_pos _).le (le_of_add_le_add_right le) _).trans
    (ex_pow _ _ (fun _ _ => norm_nonneg _))

theorem large_moment (T : Tests V s R)
    (tight : ((V.sets 5).card:ℝ) ≤ exp (s.h+s.W*s.n))
    (lower : exp (1-s.W) ≤ minCoeff M (V.sets 2)) :
    exp (-s.W)^(4*s.n) ≤ s.τ * exp (s.W*s.n)^2 *
      corr (unifOn (V.sets 5) (five V)) (fun y => M y*γ) (4*s.n) := by
  obtain ⟨x,hx,ne,avg⟩ := T.detect_full h unit lower
  rw [corr_eq]
  apply le_trans _ (T.compare hx ne tight (fun p => ‖pair (M p.1*γ) (M p.2*γ)‖^(4*s.n))
    (fun _ => by positivity))
  exact Law.const_le_ex_support _ (fun u hu => one_draw h unit hx (T.ν_support.subset hu) avg)

end BabaiDiameter.Testing.Tests
