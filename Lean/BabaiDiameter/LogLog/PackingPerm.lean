import BabaiDiameter.LogLog.PackingPermObstruction
import BabaiDiameter.LogLog.PackingPermRelations
import BabaiDiameter.LogLog.PackingHit

/-! Sparse short relations imply a linear upper bound on the log number of permutations. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Permutations

private theorem dispersed {G I : Type} [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (p : G →* Equiv.Perm I) (A : Finset G) (ne : A.Nonempty) {B : ℝ} (bp : 10^30 ≤ B)
    (size : log (Fintype.card I) ≤ B) {t : ℕ} (dep : (2:ℝ)^t ≤ B)
    (rel : ∀ g ∈ ball A (B^2000001), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^2000001)
    (pres : ∀ E : Finset G, E ⊆ A → E.Nonempty → ∀ S : Finset I,
      (∀ x ∈ E, ∀ y ∈ E, ∀ i ∈ S, p x i = p y i) →
      log (E.card:ℝ)+10^25*(S.card:ℝ) ≤ log (A.card:ℝ)) : False := by
  obtain ⟨σ,symm,cost,transition⟩ := hit (I := I) bp
  have bound := columns SmallBlocks.orbit_bound SmallBlocks.walk_bound p A bp size dep rel pres
  obtain ⟨μ,sub,loss⟩ := spread p A ne bp size bound σ symm cost
  obtain ⟨start,step⟩ := transition p μ loss
  exact obstruction p bp dep rel μ sub start step

end Permutations

open Permutations

theorem permutations {G I : Type} [Group G] [Fintype G] [Fintype I]
    [DecidableEq I] [Nonempty I] (p : G →* Equiv.Perm I) (A : Finset G)
    (ne : A.Nonempty) {B : ℝ} (bp : 10^30 ≤ B) (size : log (Fintype.card I) ≤ B)
    {t : ℕ} (dep : (2:ℝ)^t ≤ B)
    (rel : ∀ g ∈ ball A (B^3000000), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((Finset.univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^3000000) :
    log ((A.image p).card:ℝ) ≤ 10^26*(Fintype.card I:ℝ) := by
  by_contra! big
  obtain ⟨E,ea,en,an,room,pres⟩ := Permutations.select p A ne size big
  obtain ⟨U,un,short,fix⟩ := translate p ea en pres
  have : Nonempty (active p E) := an.to_subtype
  have dim : log (Fintype.card (active p E)) ≤ B := by
    rw [Fintype.card_coe]
    exact (log_le_log (Nat.cast_pos.mpr an.card_pos) (Nat.cast_le.mpr (card_le_univ _))).trans size
  exact Permutations.dispersed (action p (active p E)) U un bp dim dep
    (restrict_relations p bp rel room short) fix

end BabaiDiameter.LogLog.Packing
