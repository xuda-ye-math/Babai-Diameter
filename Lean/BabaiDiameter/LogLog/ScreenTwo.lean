import BabaiDiameter.LogLog.ScreenReplace

/-! Averaged comparisons for two shifts and two fixed cap laws. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open BabaiDiameter.Testing (Scale)
open Real Matrix HS Averaging
open Compare (part readout back effect back_avg effect_dot adj_norm undo score gain score_invariant score_close predictor)
open Conjugacy Posterior
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R B : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I I ℂ} {μ ν : Law G} {k l : G} {t : ℝ}
  (e : Estimate T M γ t B) (d : Shift T μ k R) (f : Shift T ν l R)
  (a : Diffuse μ s.atom) (b : Diffuse ν s.atom)

include d f a b in
theorem two_collision :
    ((T.data.ν.prod (μ.prod ν)).map (obs₂ k l)).ex
      (fun z => collision (samples (T.data.ν.prod (μ.prod ν)) Prod.fst (obs₂ k l) z)) ≤
        exp (-(s.h/2)) := by
  have h := two_shifts T.ν_mass a b
    (fun u hu => d.observation u (T.ν_support.subset hu))
    (fun u hu => f.observation u (T.ν_support.subset hu))
  have ap := s.atom_pos
  apply h.trans
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) T.top 2)
    (by positivity)).trans s.double

include e d f a b in
theorem two_score :
    (μ.prod ν).ex (fun w => score γ (back M γ μ k w.1) (back M γ ν l w.2)) ≤
      4*((1+s.ζ/2)*t) + 24*s.ε := by
  let U := T.data.ν.prod (μ.prod ν)
  let F := fun w : G × G => score γ (back M γ μ k w.1) (back M γ ν l w.2)
  let L := fun z : G × G => readout M γ μ k z.1
  let N := fun z : G × G => readout M γ ν l z.2
  let H := fun w : G × G × G => score (M w.1*γ) (L (obs₂ k l w)) (N (obs₂ k l w))
  have le : U.ex (fun w => F w.2) ≤ U.ex (fun w => H w + 24*s.ε) := by
    refine U.ex_mono_support fun w hw => ?_
    obtain ⟨u,pair⟩ := Law.mem_support_prod.mp hw
    obtain ⟨y,z⟩ := Law.mem_support_prod.mp pair
    exact replace_score e.model d e.unit e.cost (T.ν_support.subset u) y f z
  have cond := e.conditional_mean
    (fun _ hz => (sample_first hz).trans T.ν_support.subset) (two_collision d f a b)
  have est : U.ex H ≤ 4*((1+s.ζ/2)*t) :=
    predictor U Prod.fst (obs₂ k l) (fun y => M y*γ) L N cond
  rw [Law.ex_add,Law.ex_const] at le
  change (μ.prod ν).ex F ≤ _
  have eq : U.ex (fun w => F w.2) = (μ.prod ν).ex F := by
    rw [show U = T.data.ν.prod (μ.prod ν) from rfl,Law.ex_prod]
    exact T.data.ν.ex_const ((μ.prod ν).ex F)
  exact eq.symm.le.trans (le.trans (add_le_add_left est _))

include e d f a b in
theorem two_fixed :
    3*(part M γ μ k).frobeniusNorm^2 + 3*(part M γ ν l).frobeniusNorm^2 -
      2*dot (effect M γ k (square M μ)) (effect M γ l (square M ν)) ≤
      4*((1+s.ζ/2)*t) + 24*s.ε := by
  have h := two_score e d f a b
  rw [Law.ex_prod] at h
  simp only [score,Law.ex_sub,Law.ex_const_mul,Law.ex_add,Law.ex_const,
    gain_avg e.model d,gain_avg e.model f,← dot_avg,← avg_dot,back_avg] at h
  exact h

end BabaiDiameter.LogLog.Screen
