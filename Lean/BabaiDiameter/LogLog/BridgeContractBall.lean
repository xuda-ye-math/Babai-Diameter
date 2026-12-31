import BabaiDiameter.LogLog.BridgeContractFirst

/-! Transport a column test through inversion and conjugation without increasing the word-ball bound. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
open Vtlean.NonVN
variable {G : Type} [Group G]

def backwards (u : G) : G ≃ G := (rot u).toEquiv.trans (Equiv.inv G)

theorem backwards_apply (u g : G) : backwards u g = (rot u g)⁻¹ := rfl

theorem backwards_mem (u : G) (Y : Finset G) {g : G}
    (h : g ∈ Y.map (backwards u).toEmbedding) : ((rot u).symm g)⁻¹ ∈ Y := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
  rw [Equiv.toEmbedding_apply,backwards_apply,map_inv,MulEquiv.symm_apply_apply,inv_inv]
  exact hy

theorem backwards_ball (u : G) (Y : Finset G) (n : ℕ) :
    (ball (Y.map (backwards u).toEmbedding) n).card ≤ (ball Y n).card := by
  refine Finset.card_le_card_of_injOn (rot u).symm ?_ (rot u).symm.injective.injOn
  intro g hg
  obtain ⟨l,h,b,rfl⟩ := (mem_ball_iff (Nat.cast_nonneg n)).mp hg
  apply (mem_ball_iff (Nat.cast_nonneg n)).mpr
  refine ⟨l.map (rot u).symm,?_,by rwa [List.length_map],(map_list_prod _ _).symm⟩
  intro a ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  rcases h y hy with k | k
  · exact .inr (backwards_mem u Y k)
  · have m := backwards_mem u Y k
    rw [map_inv,inv_inv] at m
    exact .inl m

theorem backwards_log (u : G) (Y : Finset G) (n : ℕ) :
    log ((ball (Y.map (backwards u).toEmbedding) n).card:ℝ) ≤ log ((ball Y n).card:ℝ) :=
  log_le_log (Vtlean.NonVN.card_pos _ _) (Nat.cast_le.mpr (backwards_ball u Y n))

omit [Group G] in
theorem recover {A B : Finset G} {e : G ≃ G} (h : B ⊆ A.map e.toEmbedding) :
    B.map e.symm.toEmbedding ⊆ A := by
  intro y hy
  have m := h (Finset.mem_map_equiv.mp hy)
  simpa only [Finset.mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply] using m

end Contract

end BabaiDiameter.LogLog.Bridge
