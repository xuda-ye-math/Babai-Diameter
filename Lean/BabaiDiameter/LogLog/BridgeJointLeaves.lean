import BabaiDiameter.LogLog.BridgeJointScale

/-! Remove either real phase by comparing a nonidentity element with a noncommuting conjugate. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Joint
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

def Miss := ∀ b, b < 2*N.m → ∃ g : G, g ≠ 1 ∧ ‖U g v-v‖ ≤ N.R^(1/8:ℝ) ∧
      (p.err b g ≤ √f/N.R^90 ∨
        √(hs2 ((U g).toContinuousLinearMap.comp (p.P b)+p.P b)) ≤ √f/N.R^90)

def Hit (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) := ∀ a c : G, a ≠ 1 → c ≠ 1 → ‖U a v-v‖ ≤ N.R → ‖U c v-v‖ ≤ N.R →
      ∃ u, ‖U u v-v‖ ≤ N.R^(0.001:ℝ) ∧ ¬Commute (u*a*u⁻¹) c

theorem neg_comm (P T : Mat d) :
    hs ((-P).comp T-T.comp (-P)) = hs (P.comp T-T.comp P) := by
  rw [ContinuousLinearMap.neg_comp,ContinuousLinearMap.comp_neg,neg_sub_neg,hs_flip]

theorem phase_error (b : ℕ) (hb : b < 2*N.m) (g u : G)
    (hu : ‖U u v-v‖ ≤ N.R)
    (m : p.err b g ≤ √f/N.R^90 ∨
      √(hs2 ((U g).toContinuousLinearMap.comp (p.P b)+p.P b)) ≤ √f/N.R^90) :
    p.err b (g⁻¹*(u*g*u⁻¹)) ≤ 4*(√f/N.R^90) := by
  have k : hs ((p.P b).comp (act U u)-(act U u).comp (p.P b)) ≤ √f/N.R^250 :=
    p.comm 0 b (Nat.zero_le _) hb u (by rwa [p.start])
  have e : ∃ Q : Mat d, hs ((act U g).comp (p.P b)-Q) ≤ √f/N.R^90 ∧
      hs (Q.comp (act U u)-(act U u).comp Q) ≤ √f/N.R^250 := by
    rcases m with h|h
    · exact ⟨p.P b,h,k⟩
    · exact ⟨-p.P b,by rw [sub_neg_eq_add]; exact h,(neg_comm _ _).trans_le k⟩
  obtain ⟨Q,hq,hc⟩ := e
  have y := conjugate_matrix U _ _ u g k hc
  rw [p.err_diff]
  apply (hs_dist _ _ Q).trans
  linarith only [y,hq,N.room_mono (by decide : 90 ≤ 250) (sqrt_nonneg f)]

theorem leaf (miss : Miss p) (hit : Hit N U v) (b : ℕ) (hb : b < 2*N.m) :
    ∃ g : G, g ≠ 1 ∧ ‖U g v-v‖ ≤ mass 0*N.R^(1/8:ℝ) ∧
      p.err b g ≤ mass 0*(√f/N.R^90) := by
  obtain ⟨g,ne,h,m⟩ := miss b hb
  have s := h.trans (rpow_le_self_of_one_le N.R1 (by norm_num))
  obtain ⟨u,hu,nc⟩ := hit g g ne ne s s
  refine ⟨g⁻¹*(u*g*u⁻¹),?_,?_,?_⟩
  · intro e
    have k := inv_mul_eq_one.mp e
    apply nc
    rw [← k]
  · have z : ‖U u v-v‖ ≤ N.R^(1/8:ℝ) := hu.trans (growth_base N)
    apply (Contract.δ_mul_le U v g⁻¹ (u*g*u⁻¹)).trans
    rw [mass,pow_zero,mul_one,Contract.δ,Contract.δ,move_inv]
    linarith only [h,z,norm_conj U v u g]
  · rw [mass,pow_zero,mul_one]
    exact phase_error p b hb g u (hu.trans (Strip.lip_one N)) m

end Joint

end BabaiDiameter.LogLog.Bridge.Road
