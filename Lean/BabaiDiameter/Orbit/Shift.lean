import BabaiDiameter.Orbit.Estimate

/-! Domain checks and the two local multiplication errors of one observation. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real HS Moments Conjugacy Posterior
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t : ℝ} {μ : Law G} {k : G}

structure Shift (T : Tests V s R) (μ : Law G) (k : G) : Prop where
  key : k ∈ V.sets R
  sub : μ.support ⊆ V.sets R
  prod : ∀ y ∈ μ.support, y*k ∈ V.sets R
  observation : ∀ u ∈ V.sets 1, ∀ y ∈ μ.support, y*k*u⁻¹ ∈ V.sets R

theorem shift_of_radius {a p : ℝ} (ap : 0 ≤ a) (pp : 0 ≤ p) (fit : a+p+1 ≤ R)
    (sub : μ.support ⊆ V.sets a) (hk : k ∈ V.sets p) : Shift T μ k where
  key := V.mono (by linarith : p ≤ R) hk
  sub := sub.trans (V.mono (by linarith))
  prod := fun _ hy => V.mono (by linarith : a+p ≤ R) (V.mul ap pp (sub hy) hk)
  observation := fun _ hu _ hy => V.mono fit
    (V.mul (add_nonneg ap pp) zero_le_one (V.mul ap pp (sub hy) hk) (V.inv hu))

theorem Tests.base_dom (T : Tests V s R) : V.sets 1 ⊆ V.sets R :=
  V.mono (by linarith only [T.outer])

theorem Tests.diff_dom (T : Tests V s R) : V.sets 2 ⊆ V.sets R :=
  V.mono (by linarith only [T.outer])

namespace Shift
variable (d : Shift T μ k)
include d

theorem apply_error (h : LocalModel (V.sets R) s.ε M)
    (a : γ.frobeniusNorm ≤ 1) {u y : G} (hu : u ∈ V.sets 1) (hy : y ∈ μ.support) :
    (M y*(M k*γ) - M (y*k*u⁻¹)*(M u*γ)).frobeniusNorm ≤ 2*s.ε := by
  have eq : y*k*u⁻¹*u = y*k := inv_mul_cancel_right _ _
  have e := h.act_error (d.observation u hu y hy) (T.base_dom hu)
    (by rw [eq]; exact d.prod y hy) a
  rw [eq] at e
  apply (frobeniusNorm_sub_le_add_sub _ (M (y*k)*γ) _).trans
  linarith only [e,h.act_error' (d.sub hy) d.key (d.prod y hy) a]

theorem observed {p : G × G} (hp : p ∈ (T.data.ν.prod μ).support) :
    p.1 ∈ V.sets 1 ∧ p.2 ∈ μ.support ∧ obs k p ∈ V.sets R := by
  obtain ⟨l,r⟩ := Law.mem_support_prod.mp hp
  rw [T.ν_support] at l
  exact ⟨l,r,d.observation p.1 l p.2 r⟩

theorem collision_one (atom : Diffuse μ s.small) :
    ((T.data.ν.prod μ).map (obs k)).ex
      (fun z => collision (samples (T.data.ν.prod μ) Prod.fst (obs k) z)) ≤ exp (-(s.h/2)) := by
  have r := d.observation
  rw [← T.ν_support] at r
  exact (one_shift T.ν_mass atom r).trans ((mul_le_mul_of_nonneg_right T.top
    (mul_nonneg (exp_pos _).le s.small_pos.le)).trans s.single)

end Shift
end BabaiDiameter.Testing
