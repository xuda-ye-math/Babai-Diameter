import BabaiDiameter.LogLog.BridgeColumnPickMass

/-! A large subset on which one column has small diameter. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem choose_column {G : Type} [Group G] [Finite G] {d : ℕ}
    (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (C : E d →L[ℝ] E d) (op : ‖C‖ ≤ 1)
    (w : E d) (wp : ‖w‖ ≤ 1) (B : Finset G) {ε τ : ℝ} (en : 0 ≤ ε) (tp : 0 < τ)
    (err : ∀ g ∈ B, Real.sqrt (hs2 (C.comp (U g).toContinuousLinearMap-C)) ≤ ε)
    (N : ℕ) (np : 1 ≤ N) (A : Finset G) (ne : A.Nonempty) (sub : A ⊆ B) :
    let r := N*ε*Real.sqrt τ + Real.sqrt (τ*Real.log ((Vtlean.NonVN.ball B N).card:ℝ)/N)
    ∃ E : Finset G, E ⊆ A ∧ E.Nonempty ∧
      Real.log (A.card:ℝ)-1/τ-Real.log 2 ≤ Real.log (E.card:ℝ) ∧
      ∀ y ∈ E, ∀ z ∈ E, ‖C (U y w-U z w)‖ ≤ 4*Real.sqrt r := by
  classical
  intro r
  have : Nonempty ↥A := ne.to_subtype
  let f : ↥A → E d := fun i => C (U i.val w)
  have norm (i : ↥A) : ‖f i‖ ≤ 1 := by
    apply (C.le_opNorm _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg w) op).trans wp
  have bound (i : ↥A) : (∑ _j : Unit, ‖f i‖^2) ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg _) (norm i) (n := 2)
  obtain ⟨μ,mass,size,prox⟩ := tilt_law (fun _ : Unit => f) bound tp
  let b := fun i => f i - ∑ j, μ.mass j • f j
  have v : μ.ex (fun i => ‖b i‖^2) ≤ r :=
    column_variance U C op w wp B en tp err μ Subtype.val
      (fun i => sub i.property) b (fun _ => rfl) (prox ()) N np
  obtain ⟨S,hS,small⟩ := Column.half_mass μ (fun i => (mass i).1) b v
  obtain ⟨neS,hsize⟩ := size S hS
  let e : ↥A ↪ G := Function.Embedding.subtype (fun i => i ∈ A)
  refine ⟨S.map e,?_,neS.map,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact i.property
  · rw [Finset.card_map]
    rwa [Fintype.card_coe] at hsize
  · intro y hy z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
    have eq : C (U (e i) w-U (e j) w) = b i-b j := by
      rw [map_sub]
      exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [eq]
    exact (norm_sub_le _ _).trans (by linarith only [small i hi,small j hj])

end BabaiDiameter.LogLog.Bridge
