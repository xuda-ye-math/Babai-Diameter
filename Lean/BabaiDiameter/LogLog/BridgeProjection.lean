import BabaiDiameter.LogLog.BridgeParameters

/-! Metric projection onto a nonempty compact convex set. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

structure Body (d : ℕ) where
  carrier : Set (E d)
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  ne : carrier.Nonempty

variable {d : ℕ}

namespace Body
variable (K : Body d)

private theorem bounded : ∃ R : ℝ, ∀ x ∈ K.carrier, ‖x‖ ≤ R := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:E d)).mp K.compact.isBounded
  exact ⟨R,fun x hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using hR hx⟩

def radius : ℝ := Classical.choose K.bounded

theorem norm_le_radius {x : E d} (h : x ∈ K.carrier) : ‖x‖ ≤ K.radius :=
  Classical.choose_spec K.bounded x h

def proj (x : E d) : E d :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex K.ne K.compact.isComplete K.convex x)

theorem proj_mem (x : E d) : K.proj x ∈ K.carrier :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex K.ne K.compact.isComplete
    K.convex x)).1

theorem proj_ineq (x : E d) : ∀ q ∈ K.carrier, ⟪x-K.proj x,q-K.proj x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero K.convex (K.proj_mem x)).mp
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex K.ne K.compact.isComplete
      K.convex x)).2

private theorem compare {x z p q : E d}
    (hp : ⟪x-p,q-p⟫ ≤ 0) (hq : ⟪z-q,p-q⟫ ≤ 0) :
    ‖p-q‖^2 ≤ ⟪x-z,p-q⟫ := by
  have a := real_inner_self_eq_norm_sq (p-q)
  rw [← neg_sub p q,inner_neg_right,inner_sub_left] at hp
  rw [inner_sub_left] at hq a ⊢
  linarith only [hp,hq,a]

theorem proj_eq_iff (x p : E d) :
    K.proj x = p ↔ p ∈ K.carrier ∧ ∀ q ∈ K.carrier, ⟪x-p,q-p⟫ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨K.proj_mem x,K.proj_ineq x⟩
  · rintro ⟨hp,normal⟩
    have a := compare (K.proj_ineq x p hp) (normal _ (K.proj_mem x))
    rw [sub_self,inner_zero_left] at a
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (K.proj x-p)]))

theorem proj_firm (x z : E d) : ‖K.proj x-K.proj z‖^2 ≤ ⟪x-z,K.proj x-K.proj z⟫ :=
  compare (K.proj_ineq x _ (K.proj_mem z)) (K.proj_ineq z _ (K.proj_mem x))

theorem proj_nonexpansive (x z : E d) : ‖K.proj x-K.proj z‖ ≤ ‖x-z‖ := by
  by_cases eq : K.proj x-K.proj z = 0
  · rw [eq,norm_zero]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr eq)).mp
  rw [← sq]
  exact (K.proj_firm x z).trans (real_inner_le_norm _ _)

theorem proj_lipschitz : LipschitzWith 1 K.proj := by
  refine LipschitzWith.of_dist_le_mul fun x z => ?_
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using K.proj_nonexpansive x z

def V (c : ℝ) (x : E d) := K.proj (c • x)

theorem V_mem (c : ℝ) (x : E d) : K.V c x ∈ K.carrier := K.proj_mem _

theorem V_le (c : ℝ) (x : E d) : ‖K.V c x‖ ≤ K.radius := K.norm_le_radius (K.V_mem c x)

theorem V_continuous (c : ℝ) : Continuous (K.V c) :=
  K.proj_lipschitz.continuous.comp (by fun_prop)

theorem V_dist {c : ℝ} (hc : 0 ≤ c) (x z : E d) : ‖K.V c x-K.V c z‖ ≤ c * ‖x-z‖ := by
  apply (K.proj_nonexpansive _ _).trans_eq
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc]

end Body

end BabaiDiameter.LogLog.Bridge
