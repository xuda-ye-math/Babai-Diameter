import BabaiDiameter.LogLog.BridgeSegmentCover

/-! Every admissible prefix can be extended to a new segment by paying a positive cost at each step. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

def CanStep (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) : Prop :=
  ∀ {w : E d} {K : List (Step G d)}, Path N U v w K → pathCost K ≤ N.allowance →
    ∃ a : Step G d, Path N U w a.next [a]

theorem can_step {G : Type} [Group G] [Fintype G] {d : ℕ}
    (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) (S D : Finset G)
    (one : 1 ∈ S) (count : N.J = Real.log (D.card:ℝ)-Real.log (S.card:ℝ))
    (small : ∀ h ∈ S, ‖U h v-v‖ ≤ N.R^1134)
    (cover : ∀ h, ‖U h v-v‖ ≤ N.R^1154 → h ∈ D) :
    CanStep N U v := by
  intro w K p budget
  let s : Frame G d := ⟨N,U,w,S,D,one,count,p.small budget small⟩
  have into := s.covers v (p.shift_le budget) cover
  obtain ⟨σ,ε,t,adm⟩ := s.exists_admissible into
  let a : Step G d := ⟨s,into,σ,ε,t,adm⟩
  exact ⟨a,.cons a rfl rfl (.nil _)⟩

theorem pathCost_singleton (a : Step G d) : pathCost [a] = a.ε := by
  rw [pathCost_cons,pathCost_nil,add_zero]

theorem CanStep.reach (step : CanStep N U v) (n : ℕ)
    {x : ℝ} (xp : 0 < x) (cap : x ≤ (n:ℝ)*exp (-log N.R/100))
    {K : List (Step G d)} (p : Path N U v w K)
    (budget : pathCost K + (x+1) ≤ N.allowance) :
    ∃ u L, Path N U w u L ∧ x ≤ pathCost L ∧ pathCost L ≤ x+1 := by
  induction n generalizing x K w with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at cap
    exact (xp.not_ge cap).elim
  | succ n ih =>
    obtain ⟨a,q⟩ := step p (by linarith only [budget,xp])
    by_cases stop : x ≤ a.ε
    · refine ⟨a.next,[a],q,?_,?_⟩
      · rwa [pathCost_singleton]
      · rw [pathCost_singleton]
        linarith only [xp,a.adm.1.e1]
    have low := a.low (q.scale (by simp))
    rw [Nat.cast_succ,add_mul,one_mul] at cap
    have room : pathCost (K ++ [a]) + (x-a.ε+1) ≤ N.allowance := by
      rw [pathCost_append,pathCost_singleton]
      linarith only [budget]
    obtain ⟨u,L,r,lo,hi⟩ := ih (sub_pos.mpr (lt_of_not_ge stop))
      (by linarith only [cap,low]) (p.append q) room
    refine ⟨u,[a] ++ L,q.append r,?_,?_⟩
    · rw [pathCost_append,pathCost_singleton]
      linarith only [lo]
    · rw [pathCost_append,pathCost_singleton]
      linarith only [hi]

end BabaiDiameter.LogLog.Bridge
