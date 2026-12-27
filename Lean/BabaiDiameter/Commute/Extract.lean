import BabaiDiameter.Commute.Mean

/-! Extraction of an almost fixed component from the mean of a diffuse law. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Part
open Matrix HS Real Moments Averaging
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {A B : Matrix I J ℂ} {ρ : Law (Law G)}
  {μ : Law G} (a : Part T M A B t η ρ)
include a

theorem mean_near (sub : μ.support ⊆ V.sets (24*T.r)) :
    (op ρ M*(avg μ M*A)-avg μ M*B).frobeniusNorm^2 ≤ 100*η*t := by
  rw [avg_mul,mul_avg,avg_mul,← avg_sub]
  exact (avg_sq _ _).trans (μ.ex_le_const_support fun v hv =>
    a.near v (V.mono (by linarith only [T.r_one] : 24*T.r ≤ 40*T.r) (sub hv)))

omit a [Group G] [DecidableEq I] in
theorem mean_fixed
    (low : μ.ex (fun z => (M z*B-B).frobeniusNorm^2) ≤ 9000*η*t) :
    (avg μ M*B-B).frobeniusNorm^2 ≤ 9000*η*t := by
  have e := avg_sq μ (fun z => M z*B-B)
  rw [avg_sub,avg_const,← avg_mul] at e
  exact e.trans low

theorem recover (sub : μ.support ⊆ V.sets (24*T.r))
    (low : μ.ex (fun z => (M z*B-B).frobeniusNorm^2) ≤ 9000*η*t) :
    (op ρ M*(avg μ M*A)-B).frobeniusNorm^2 ≤ 20000*η*t := by
  apply le_trans (twice _ (avg μ M*B) _)
  linarith only [a.mean_near sub,mean_fixed low,a.pos]

end BabaiDiameter.Testing.Part
