import BabaiDiameter.LogLog.BridgeContractScaleBack

/-! Restrict one inverse column and return to the original labels. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
open Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
  {f r : ℝ}
  {F Y : Finset G} {x : G}

theorem one_column (large : N.J ≤ f) (rp : 0 < r)
    (size : log ((ball Y N.columnLength).card:ℝ) ≤ 2*f)
    (D : E d →L[ℝ] E d) (op : ‖D‖ ≤ N.growth) (u : G) (c : E d)
    (cn : ‖c‖ ≤ 3*N.growth*r)
    (err : ∀ y ∈ Y, √(hs2 (D.comp (U (rot u y)).toContinuousLinearMap-D)) ≤ N.penalty f)
    (A : Finset G) (ne : A.Nonempty) (sub : A ⊆ Y) :
    ∃ H : Finset G, H ⊆ A ∧ H.Nonempty ∧ log (A.card:ℝ)-N.loss 1 f ≤ log (H.card:ℝ) ∧
      ∀ y ∈ H, ∀ t ∈ H, ‖D (U (rot u y)⁻¹ c)-D (U (rot u t)⁻¹ c)‖ ≤ 12*(r/N.R^5) := by
  let e := backwards u
  let B := Y.map e.toEmbedding
  let P := N.growth⁻¹ • D
  let h := (3*N.growth*r)⁻¹ • c
  have ep : 0 < 3*N.growth*r := mul_pos (mul_pos (by norm_num) N.growth_pos) rp
  have test (g : G) (hg : g ∈ B) :
      √(hs2 (P.comp (U g).toContinuousLinearMap-P)) ≤ N.penalty f := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hg
    exact (normalized_test (N := N) U D (rot u y)).trans (err y hy)
  obtain ⟨K,kSub,kNe,kLog,kPair⟩ := choose_column U P (normalized_op D op)
    h (Expansion.normalized ep cn) B (N.penalty_nonneg f) (N.tau_pos large) test
    N.columnLength N.columnLength_pos (A.map e.toEmbedding) ne.map (Finset.map_subset_map.mpr sub)
  refine ⟨K.map e.symm.toEmbedding,recover kSub,kNe.map,?_,?_⟩
  · rw [Finset.card_map,Scale.loss,←sub_sub]
    rwa [Finset.card_map] at kLog
  · intro y hy t ht
    rw [Finset.mem_map_equiv,Equiv.symm_symm] at hy ht
    have k := kPair _ hy _ ht
    have b := N.column_width large ((backwards_log u Y N.columnLength).trans size)
    exact undo_norm U D rp c _ _ (k.trans (mul_le_mul_of_nonneg_left b (by norm_num)))

end Contract

end BabaiDiameter.LogLog.Bridge
