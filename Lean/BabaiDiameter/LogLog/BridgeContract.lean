import BabaiDiameter.LogLog.BridgeContractHigh

/-! Simultaneous contraction of left differences across two consecutive segments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem contract {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
    (p : Path N U v w L) (q : Path N U w z M)
    (lp : pathCost L ≤ N.allowance) (lq : pathCost M ≤ N.allowance)
    {f r : ℝ} (large : N.J ≤ f) (rp : 0 < r) (hi : r ≤ N.R^(0.335:ℝ))
    (F : Finset G) (fk : (F.card:ℝ) ≤ N.R^(0.002:ℝ)) (x : G) (Y : Finset G) (ne : Y.Nonempty)
    (size : N.R^4 < f → log ((Vtlean.NonVN.ball Y ⌈N.R^30⌉₊).card:ℝ) ≤ 2*f)
    (a : ∀ u ∈ F, ∀ g ∈ insert x Y,
      Ready U v (forward (L.map Step.data)) (forward (M.map Step.data)) r
        (√f/N.R^80) (u*g*u⁻¹)) :
    ∃ A : Finset G, A ⊆ Y ∧ A.Nonempty ∧ log (Y.card:ℝ)-f/N.R^2 ≤ log (A.card:ℝ) ∧
      ∀ u ∈ F, ∀ y ∈ A, ∀ t ∈ A, ‖U (u*((t⁻¹*x*t)⁻¹*(y⁻¹*x*y))*u⁻¹) z-z‖ ≤ r/N.R^3 := by
  have tests : Contract.Tests N U v L M f r F x Y := fun u hu =>
    ⟨a u hu x (Finset.mem_insert_self _ _),fun y hy => a u hu y (Finset.mem_insert_of_mem hy)⟩
  have select : ∃ H : Finset G, H ⊆ Y ∧ H.Nonempty ∧
      log (Y.card:ℝ)-f/N.R^2 ≤ log (H.card:ℝ) ∧ Contract.Tight N U z r F x H := by
    rcases le_or_gt f (N.R^4) with low | high
    · exact ⟨Y,Finset.Subset.refl _,ne,
        sub_le_self _ (div_nonneg (N.Jp.le.trans large) (sq_nonneg _)),
        Contract.low_tight p q lp lq large low rp hi tests⟩
    · exact Contract.high p q lp lq large high rp hi fk ne (size high) tests
  obtain ⟨A,sub,an,h,k⟩ := select
  exact ⟨A,sub,an,h,fun u hu y hy t ht =>
    (Contract.δ_pair U z u x y t).trans_le (k u hu y hy t ht)⟩

end BabaiDiameter.LogLog.Bridge
