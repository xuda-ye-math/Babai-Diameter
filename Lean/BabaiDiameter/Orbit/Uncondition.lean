import BabaiDiameter.Orbit.Shift

/-! Remove the observation without changing inner products within an observed fiber. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real HS Moments Conjugacy Posterior
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t : ℝ} {μ : Law G} {k : G}

noncomputable def proxy (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (k : G) (p : G × G) :=
  M (obs k p) * (M p.1*γ)

namespace Estimate
variable (e : Estimate T M γ t) (d : Shift T μ k)
include e d

theorem proxy_corr (atom : Diffuse μ s.small) :
    corr (T.data.ν.prod μ) (proxy M γ k) (4*s.n) ≤ ((1+s.ζ/2)*t)^(4*s.n) := by
  have step := Posterior.remove (T.data.ν.prod μ) Prod.fst (obs k)
    (fun a => HS.vec (M a*γ)) (fun p => HS.vec (proxy M γ k p))
    (by
      intro p hp q _ eq
      rw [vec_ip,vec_ip,proxy,proxy,← eq,
        pair_cancel (e.model.unitary _ (d.observed hp).2.2)]) (2*s.n)
  rw [show 2*(2*s.n) = 4*s.n by omega] at step
  exact step.trans (e.conditional (fun z hz => (sample_first hz).trans T.ν_support.subset)
    (d.collision_one atom))

theorem proxy_error {p q : G × G} (hp : p ∈ (T.data.ν.prod μ).support)
    (hq : q ∈ (T.data.ν.prod μ).support) :
    ‖pair (M p.2*(M k*γ)) (M q.2*(M k*γ)) - pair (proxy M γ k p) (proxy M γ k q)‖ ≤ 4*s.ε := by
  obtain ⟨pu,py,pz⟩ := d.observed hp
  obtain ⟨qu,qy,_⟩ := d.observed hq
  apply le_trans (pair_lip (by rw [e.model.act (d.sub qy),e.model.act d.key,e.unit])
    (by rw [proxy,e.model.act pz,e.model.act (T.base_dom pu),e.unit]))
  apply (add_le_add (d.apply_error e.model e.unit.le pu py)
    (d.apply_error e.model e.unit.le qu qy)).trans_eq
  ring

theorem fixed_corr (atom : Diffuse μ s.small) :
    corr μ (fun y => M y*(M k*γ)) (4*s.n) ≤ ((1+s.ζ)*t)^(4*s.n) := by
  have tp := e.pos
  have zp := s.zp
  have en := s.en
  rw [corr,← moment_snd T.data.ν]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (s.room e.floor) (4*s.n))
  apply perturb _ (w := fun p => HS.vec (proxy M γ k p)) (by positivity)
    (by positivity) _ (e.proxy_corr d atom)
  intro p hp q hq
  rw [vec_ip,vec_ip,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (e.proxy_error d hp hq) le_rfl)

end Estimate
end BabaiDiameter.Testing
