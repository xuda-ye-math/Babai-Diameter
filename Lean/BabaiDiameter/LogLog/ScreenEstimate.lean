import BabaiDiameter.LogLog.ScreenConditional
import BabaiDiameter.LogLog.ScreenModel

/-! From short coefficient tests to moment control on matrix vectors. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open BabaiDiameter.Testing (Scale)
open Real Matrix HS Moments Conjugacy
variable {G I α : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I I ℂ} {t b : ℝ}

structure Estimate (T : Radii V s R) (M : G → Matrix I I ℂ) (γ : Matrix I I ℂ)
    (t b : ℝ) : Prop where
  regular : T.Regular
  cost : γ.opNorm^2 ≤ b
  model : Model (V.sets R) s.ε b M
  unit : γ.frobeniusNorm = 1
  floor : exp (-(3*s.W)) ≤ t
  bound : maxCoeff M T.X (γ*γᴴ) ≤ t

namespace Estimate
variable (e : Estimate T M γ t b)
include e

theorem pos : 0 < t := (exp_pos _).trans_le e.floor

theorem tested {x : G} (hx : x ∈ T.X) :
    ‖coefficient M (γ*γᴴ) x‖ ≤ t :=
  (le_maxCoeff hx (T.mem.mp hx).2.1).trans e.bound

theorem good : T.Good (fun a => HS.vec (M a*γ)) t := by
  have dom : V.sets 1 ⊆ V.sets R := V.mono (by linarith only [T.outer])
  refine ⟨e.regular,e.floor,fun a ha => by rw [vec_norm,e.model.laws.act (dom ha),e.unit],?_⟩
  intro a ha b hb hx
  rw [vec_ip,add_comm]
  have hd := V.mono (by linarith only [T.outer] : 2 ≤ R) (T.subset hx)
  exact (norm_le_norm_sub_add _ (coefficient M (γ*γᴴ) (a⁻¹*b))).trans
    (add_le_add (e.model.act_pair (dom ha) (dom hb) hd e.unit e.cost) (e.tested hx))

theorem conditional {ρ : Law α} {q : α → Law G}
    (sub : ∀ z ∈ ρ.support, (q z).support ⊆ V.sets 1)
    (collision_le : ρ.ex (fun z => collision (q z)) ≤ exp (-(s.h/2))) :
    ρ.ex (fun z => corr (q z) (fun a => M a*γ) (4*s.n)) ≤ ((1+s.ζ/2)*t)^(4*s.n) :=
  e.good.conditional sub collision_le

theorem conditional_mean {ρ : Law α} {q : α → Law G}
    (sub : ∀ z ∈ ρ.support, (q z).support ⊆ V.sets 1)
    (collision_le : ρ.ex (fun z => collision (q z)) ≤ exp (-(s.h/2))) :
    ρ.ex (fun z => (avg (q z) (fun a => M a*γ)).frobeniusNorm^2) ≤ (1+s.ζ/2)*t :=
  corr_low _ _ (by have := s.np; omega) (by have := s.zp; have := e.pos; positivity)
    (e.conditional sub collision_le)

end Estimate
end BabaiDiameter.LogLog.Screen
