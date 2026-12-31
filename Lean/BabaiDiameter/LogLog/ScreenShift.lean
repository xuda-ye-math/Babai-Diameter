import BabaiDiameter.LogLog.ScreenEstimate

/-! Domain checks and the two local multiplication errors of one observation. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open BabaiDiameter.Testing (Scale)
open Real Matrix HS Moments Conjugacy Posterior
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I I ℂ} {b S : ℝ} {μ : Law G} {k : G}

structure Shift (T : Radii V s R) (μ : Law G) (k : G) (S : ℝ) : Prop where
  room : R ≤ S
  key : k ∈ V.sets S
  sub : μ.support ⊆ V.sets S
  prod : ∀ y ∈ μ.support, y*k ∈ V.sets S
  observation : ∀ u ∈ V.sets 1, ∀ y ∈ μ.support, y*k*u⁻¹ ∈ V.sets S

theorem shift_of_radius {a p : ℝ} (ap : 0 ≤ a) (pp : 0 ≤ p) (fit : a+p+1 ≤ R)
    (sub : μ.support ⊆ V.sets a) (hk : k ∈ V.sets p) : Shift T μ k R where
  room := le_rfl
  key := V.mono (by linarith : p ≤ R) hk
  sub := sub.trans (V.mono (by linarith))
  prod := fun _ hy => V.mono (by linarith : a+p ≤ R) (V.mul ap pp (sub hy) hk)
  observation := fun _ hu _ hy => V.mono fit
    (V.mul (add_nonneg ap pp) zero_le_one (V.mul ap pp (sub hy) hk) (V.inv hu))

theorem Radii.base_dom (T : Radii V s R) : V.sets 1 ⊆ V.sets R :=
  V.mono (by linarith only [T.outer])

theorem Radii.diff_dom (T : Radii V s R) : V.sets 2 ⊆ V.sets R :=
  V.mono (by linarith only [T.outer])

namespace Shift
variable (d : Shift T μ k S)
include d

theorem apply_error (h : Model (V.sets S) s.ε b M)
    (a : γ.frobeniusNorm ≤ 1) (cost : γ.opNorm^2 ≤ b) {u y : G} (hu : u ∈ V.sets 1) (hy : y ∈ μ.support) :
    (M y*(M k*γ) - M (y*k*u⁻¹)*(M u*γ)).frobeniusNorm ≤ 2*s.ε := by
  have eq : y*k*u⁻¹*u = y*k := inv_mul_cancel_right _ _
  have e := h.act_error (d.observation u hu y hy) (V.mono d.room (T.base_dom hu))
    (by rw [eq]; exact d.prod y hy) a cost
  rw [eq] at e
  apply (frobeniusNorm_sub_le_add_sub _ (M (y*k)*γ) _).trans
  have f := h.act_error (d.sub hy) d.key (d.prod y hy) a cost
  rw [frobeniusNorm_sub_comm] at f
  linarith only [e,f]

theorem observed {p : G × G} (hp : p ∈ (T.data.ν.prod μ).support) :
    p.1 ∈ V.sets 1 ∧ p.2 ∈ μ.support ∧ obs k p ∈ V.sets S := by
  obtain ⟨l,r⟩ := Law.mem_support_prod.mp hp
  rw [T.ν_support] at l
  exact ⟨l,r,d.observation p.1 l p.2 r⟩

omit d in
theorem collision_one (d : Shift T μ k R) (atom : Diffuse μ s.small) :
    ((T.data.ν.prod μ).map (obs k)).ex
      (fun z => collision (samples (T.data.ν.prod μ) Prod.fst (obs k) z)) ≤ exp (-(s.h/2)) := by
  have r := d.observation
  rw [← T.ν_support] at r
  exact (one_shift T.ν_mass atom r).trans ((mul_le_mul_of_nonneg_right T.top
    (mul_nonneg (exp_pos _).le s.small_pos.le)).trans s.single)

end Shift
end BabaiDiameter.LogLog.Screen
