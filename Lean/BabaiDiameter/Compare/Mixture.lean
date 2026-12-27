import BabaiDiameter.Compare.Two

/-! Near agreement of the two averaged estimates, including equal shifts. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Stage
open Matrix HS Averaging Compare
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t p η : ℝ} {ρ : Law (Law G)}
  (a : Stage T M γ t p η ρ) {k l : G}
include a

theorem two (hk : k ∈ V.sets p) (hl : l ∈ V.sets p) :
    3*dot (M k*γ) (op ρ M*(M k*γ)) + 3*dot (M l*γ) (op ρ M*(M l*γ)) -
      2*dot (effect M γ k (op ρ M)) (effect M γ l (op ρ M)) ≤
      4*((1+s.ζ/2)*t) + 24*s.ε := by
  have ge := ρ.ex_le_const_support (fun μ hμ => ρ.ex_le_const_support
    (fun ν hν => two_fixed a.e (a.shift hμ hk) (a.shift hν hl) (a.pack hμ).atom
      (a.pack hν).atom))
  simp only [Law.ex_sub,Law.ex_const_mul,Law.ex_add,Law.ex_const,
    ← dot_avg,← avg_dot,effect_avg] at ge
  rw [value,value]
  exact ge

theorem agreement (hk : k ∈ V.sets p) (hl : l ∈ V.sets p) :
    (1-11*η)*t ≤ dot (effect M γ k (op ρ M)) (effect M γ l (op ρ M)) := by
  linarith only [a.two hk hl,a.lower hk,a.lower hl,a.small_error,
    mul_le_mul_of_nonneg_right a.param.le a.e.pos.le,
    mul_nonneg a.param.pos.le a.e.pos.le]

theorem effect_norm (hk : k ∈ V.sets p) :
    (effect M γ k (op ρ M)).frobeniusNorm = (op ρ M*(M k*γ)).frobeniusNorm :=
  adj_norm (a.e.model.unitary _ (a.dom hk)) _

theorem part_lower (hk : k ∈ V.sets p) :
    (1-11*η)*t ≤ (op ρ M*(M k*γ)).frobeniusNorm^2 := by
  have le := a.agreement hk hk
  rwa [dot_self,a.effect_norm hk] at le

theorem part_upper (hk : k ∈ V.sets p) :
    (op ρ M*(M k*γ)).frobeniusNorm^2 ≤ (1+η)*t :=
  (a.valid.square_le _).trans (a.upper hk)

theorem component :
    (1-11*η)*t ≤ (op ρ M*γ).frobeniusNorm^2 ∧
    (op ρ M*γ).frobeniusNorm^2 ≤ (1+η)*t := by
  simpa only [a.e.model.identity,Matrix.one_mul] using
    And.intro (a.part_lower (V.one a.pp)) (a.part_upper (V.one a.pp))

theorem near (hk : k ∈ V.sets p) :
    (op ρ M*(M k*γ)-M k*(op ρ M*γ)).frobeniusNorm^2 ≤ 24*η*t := by
  have le := a.agreement hk (V.one a.pp)
  simp only [effect,a.e.model.identity,Matrix.one_mul,conjTranspose_one] at le
  rw [dot_adj,conjTranspose_conjTranspose] at le
  rw [HS.sub_sq,a.e.model.act (a.dom hk)]
  linarith only [a.part_upper hk,a.component.2,le]

end BabaiDiameter.Testing.Stage
