import BabaiDiameter.LogLog.PackingLayerBuild

/-! A simultaneous family of tests over the entire derived series. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Ladder Subgroup
open scoped Classical commutatorElement

theorem layers {G : Type} [Group G] [Fintype G] (V : BallSystem G) {t m : ℕ}
    (sol : Layers.term (⊤ : Subgroup G) t = ⊥) {v s r : ℝ} (lo : 10 ≤ v)
    (room : ((t:ℝ)+1)*(m+1)*10000*v ≤ s) (len : (4:ℝ)^t*s ≤ r)
    (short : ShortChains (V.sets r:Set G) m) :
    ∃ B : ℕ → Finset G,
      (∀ l ≤ 16, 1 ∈ B l ∧ B l ⊆ V.sets r ∧ ∀ z ∈ B l, z⁻¹ ∈ B l) ∧
      (∀ l < 16, ∀ g ∈ V.sets (v/2), ∀ z ∈ B l, g*z*g⁻¹ ∈ B (l+1)) ∧
      (∀ x ∈ B 16, ∀ y ∈ B 16, ∀ z ∈ B 16, Commute ⁅x,y⁆ z) ∧
      (∀ x ∈ V.sets 2, (∀ a ∈ B 0, Commute x a) →
        ∀ y ∈ V.sets 2, (∀ a ∈ B 0, Commute y a) → Commute x y) := by
  have guard : Guard V ⊤ t s := by
    intro x hx y _
    have eq := derived hx
    rw [sol,mem_bot] at eq
    rw [eq]
    exact Commute.one_left _
  have pre : Preserved V v s ⊤ := fun _ _ _ _ _ => mem_top _
  obtain ⟨B,fam⟩ := construct lo short room le_rfl len guard pre
  refine ⟨fun l => (B l).toFinset,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨one,sub,inv⟩ := fam.basic l hl
    exact ⟨Set.mem_toFinset.mpr one,fun _ h => (sub _ (Set.mem_toFinset.mp h)).2,
      fun _ h => Set.mem_toFinset.mpr (inv _ (Set.mem_toFinset.mp h))⟩
  · simpa only [Set.mem_toFinset] using fam.conj
  · simpa only [Set.mem_toFinset] using fam.central
  · simp only [Set.mem_toFinset]
    exact fun x hx u y hy w => fam.pairs x hx (mem_top _) u y hy (mem_top _) w

end BabaiDiameter.LogLog.Packing
