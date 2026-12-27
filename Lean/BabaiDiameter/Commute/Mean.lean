import BabaiDiameter.Commute.Cancel

/-! Both component vectors move little under the same commutator law. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Part
open Matrix HS Real Moments Averaging
open scoped commutatorElement
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {A B : Matrix I J ℂ} {ρ : Law (Law G)}
  {μ : Law G} (a : Part T M A B t η ρ)
include a

theorem fixed_one :
    (differences ρ).ex (fun x => (M x*B-B).frobeniusNorm^2) ≤ 1000*η*t := by
  simpa only [a.model.identity,Matrix.one_mul] using a.fixed 1
    (V.one (by linarith only [T.r_one] : 0 ≤ 40*T.r))

theorem fixed_comm (sub : μ.support ⊆ V.sets (6*T.r)) :
    (commLaw (differences ρ) μ).ex (fun z => (M z*B-B).frobeniusNorm^2) ≤ 9000*η*t := by
  rw [commLaw,Law.ex_map,Law.ex_prod']
  refine μ.ex_le_const_support fun y hy => ?_
  have hv := V.mono (by linarith only [T.r_one] : 6*T.r ≤ 40*T.r) (V.inv (sub hy))
  have le := (differences ρ).ex_mono_support
    (fun x hx => comm_point T a.model (a.range hx) (sub hy) a.norm)
  rw [Law.ex_add,Law.ex_add,Law.ex_const,Law.ex_const_mul,Law.ex_const_mul] at le
  linarith only [a.pos,a.error,le,a.fixed _ hv,a.fixed_one]

theorem fixed_reverse (sub : μ.support ⊆ V.sets (6*T.r)) :
    (commLaw μ (differences ρ)).ex (fun z => (M z*B-B).frobeniusNorm^2) ≤ 9000*η*t := by
  have le := a.fixed_comm sub
  rw [commLaw,Law.ex_map,Law.ex_prod'] at le
  rw [commLaw,Law.ex_map,Law.ex_prod]
  apply le_trans _ le
  apply le_of_eq
  refine μ.ex_congr_support fun y hy => Law.ex_congr_support _ fun x hx => ?_
  rw [← comm_swap x y,invert_move a.model (T.comm_dom (Tests.comm_mem (a.range hx) (sub hy)))]

end BabaiDiameter.Testing.Part
