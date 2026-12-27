import BabaiDiameter.Components.Part

/-! Stability of the first component after translating by the selected law. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Stage
open Real Matrix HS Averaging
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t p η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {ρ : Law (Law G)}
  (a : Stage T M γ t p η ρ) {v k : G}
  (hv : v ∈ V.sets R) (hk : k ∈ V.sets R) (hvk : v*k ∈ V.sets p)
include a hv hk hvk

theorem product_near :
    (op ρ M*(M v*(M k*γ)) - M v*(M k*(op ρ M*γ))).frobeniusNorm^2 ≤ 100*η*t := by
  apply (three _ (op ρ M*(M (v*k)*γ)) (M (v*k)*(op ρ M*γ)) _).trans
  have first := a.e.model.act_error' hv hk (a.dom hvk) a.e.unit.le
  have last := a.e.model.act_error hv hk (a.dom hvk) ((a.valid.norm_le γ).trans a.e.unit.le)
  rw [← Matrix.mul_sub]
  have b := pow_le_pow_left₀ (frobeniusNorm_nonneg _) ((a.valid.norm_le _).trans first) 2
  linarith only [b,pow_le_pow_left₀ (frobeniusNorm_nonneg _) last 2,a.sq_error,
    a.near hvk,mul_pos a.param.pos a.e.pos]

theorem product_fixed :
    (differences ρ).ex (fun z => (M z*(M v*(M k*(op ρ M*γ))) -
      M v*(M k*(op ρ M*γ))).frobeniusNorm^2) ≤ 1000*η*t := by
  have last := a.e.model.act_error hv hk (a.dom hvk) ((a.valid.norm_le γ).trans a.e.unit.le)
  have le := (differences ρ).ex_mono_support (fun z hz =>
    HS.displacement (M (v*k)*(op ρ M*γ)) (M v*(M k*(op ρ M*γ)))
      (a.e.model.unitary _ (T.six_dom (a.range hz))))
  rw [Law.ex_add,Law.ex_const_mul,Law.ex_const] at le
  linarith only [le,pow_le_pow_left₀ (frobeniusNorm_nonneg _) last 2,a.sq_error,
    a.fixed hvk,mul_pos a.param.pos a.e.pos]

end BabaiDiameter.Testing.Stage
