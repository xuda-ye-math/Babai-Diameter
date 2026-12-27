import BabaiDiameter.Correction.Increment

/-! Compactness for unitary maps with a joint error and displacement budget. -/
set_option autoImplicit false
namespace BabaiDiameter.Correction
open Matrix HS
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] {δ : ℝ}

open Metric

def budget (f : G → Matrix I I ℂ) (δ : ℝ) : Set ((G → Matrix I I ℂ) × ℝ) :=
  {p | p.2 ∈ Set.Icc 0 δ ∧ Almost p.1 p.2 ∧
    ∀ x, (p.1 x - f x).opNorm ≤ 4 * (δ - p.2)}

theorem closed_budget (f : G → Matrix I I ℂ) (δ : ℝ) :
    IsClosed (budget f δ) := by
  have each (g : G) : Continuous (fun p : (G → Matrix I I ℂ) × ℝ => p.1 g) :=
    (continuous_apply g).comp continuous_fst
  have hc : IsClosed {p : (G → Matrix I I ℂ) × ℝ | Almost p.1 p.2} := by
    simp only [show ∀ (u : G → Matrix I I ℂ) (d : ℝ), Almost u d ↔
      (∀ x, u x ∈ unitaryGroup I ℂ) ∧ (∀ x y, (u (x*y) - u x*u y).opNorm ≤ d)
      from fun _ _ => ⟨fun p => ⟨p.unitary,p.error⟩,fun p => ⟨p.1,p.2⟩⟩,
      mem_unitaryGroup_iff',opNorm_eq_norm]
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq ((each i).star.mul (each i)) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((each (x*y)).sub ((each x).mul (each y))).norm continuous_snd
  rw [budget,Set.ofPred_and,Set.ofPred_and]
  refine IsClosed.inter (isClosed_Icc.preimage continuous_snd) ?_
  apply hc.inter
  simp only [Set.ofPred_forall,opNorm_eq_norm]
  exact isClosed_iInter fun x => isClosed_le ((each x).sub continuous_const).norm
    (continuous_const.mul (continuous_const.sub continuous_snd))

theorem compact_budget [Fintype G] (f : G → Matrix I I ℂ) (δ : ℝ) :
    IsCompact (budget f δ) := by
  apply ((isCompact_closedBall (0 : G → Matrix I I ℂ) 1).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=δ))).of_isClosed_subset (closed_budget _ _)
  intro p hp
  refine ⟨?_,hp.1⟩
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  rw [← opNorm_eq_norm]
  exact opNorm_le_one_of_unitary (hp.2.1.unitary x)

end BabaiDiameter.Correction
