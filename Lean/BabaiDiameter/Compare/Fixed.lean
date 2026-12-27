import BabaiDiameter.Compare.Mixture
import BabaiDiameter.Compare.Triangle
import BabaiDiameter.Averaging.Movement

/-! Every short translate of the chosen component has small displacement. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Stage
open Matrix HS Averaging
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t p η : ℝ} {ρ : Law (Law G)}
  (a : Stage T M γ t p η ρ) {k : G}
include a

theorem fixed (hk : k ∈ V.sets p) :
    (differences ρ).ex (fun z =>
      (M z*(M k*(op ρ M*γ))-M k*(op ρ M*γ)).frobeniusNorm^2) ≤ 250*η*t := by
  have u := a.part_movement (A := M k*γ)
    (by rw [a.e.model.act (a.dom hk),a.e.unit])
  have h := (differences ρ).ex_mono_support
    (fun z hz => HS.displacement (op ρ M*(M k*γ)) (M k*(op ρ M*γ))
      (a.e.model.unitary z (T.six_dom (a.range hz))))
  rw [Law.ex_add,Law.ex_const_mul,Law.ex_const] at h
  linarith only [h,u,a.near hk,a.upper hk,a.part_lower hk,a.small_error,
    mul_nonneg a.param.pos.le a.e.pos.le]

theorem residual_size :
    1-t-13*η*t ≤ (γ-op ρ M*γ).frobeniusNorm^2 ∧
    (γ-op ρ M*γ).frobeniusNorm^2 ≤ 1-t+7*η*t := by
  rw [HS.sub_sq,a.e.unit]
  constructor <;> linarith only [a.lower_one,a.upper_one,a.component.1,a.component.2]

end BabaiDiameter.Testing.Stage
