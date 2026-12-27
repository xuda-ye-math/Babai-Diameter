import BabaiDiameter.OrbitSize.Collision

/-! An invariant supermodular function attains its maximum at an invariant
subspace. Choose the maximizer of greatest dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Restriction
open Module Submodule OrbitSize Finset
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  {ρ : H →* (V ≃ₗ[K] V)}

theorem stable (irr : Irreducible ρ) {U : Submodule K V}
    (fix : ∀ h, U.map (ρ h).toLinearMap ≤ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases zero : U = ⊥
  · exact Or.inl zero
  obtain ⟨v,hv,nv⟩ := U.ne_bot_iff.mp zero
  right
  apply top_unique
  rw [← irr v nv]
  apply span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact fix g ⟨v,hv,rfl⟩

variable [FiniteDimensional K V]
omit [FiniteDimensional K V] in
theorem maximize [Finite V] (f : Submodule K V → ℝ) :
    ∃ U, (∀ W, f W ≤ f U) ∧ ∀ W, f U ≤ f W → finrank K W ≤ finrank K U := by
  classical
  let : Fintype (Submodule K V) := Fintype.ofFinite _
  obtain ⟨U,_,best⟩ := exists_max_image univ f univ_nonempty
  let B := univ.filter (fun W => f U ≤ f W)
  have ne : B.Nonempty := ⟨U,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  obtain ⟨T,ht,top⟩ := exists_max_image B (fun W => finrank K W) ne
  have lo := (mem_filter.mp ht).2
  exact ⟨T,fun W => (best W (mem_univ _)).trans lo,fun W hw =>
    top W (mem_filter.mpr ⟨mem_univ _,lo.trans hw⟩)⟩

theorem maximum [Finite V] (irr : Irreducible ρ) (f : Submodule K V → ℝ)
    (cov : ∀ U h, f (U.map (ρ h).toLinearMap) = f U)
    (sup : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W))
    (zero : f ⊥ ≤ 0) (top : f ⊤ ≤ 0) (W : Submodule K V) : f W ≤ 0 := by
  obtain ⟨U,best,largest⟩ := maximize f
  have fix (h : H) : U.map (ρ h).toLinearMap ≤ U := by
    let T := U.map (ρ h).toLinearMap
    have eq : f T = f U := cov U h
    have step : f U ≤ f (U ⊔ T) := by linarith only [sup U T,eq,best (U ⊓ T)]
    by_contra no
    have lt : U < U ⊔ T := lt_of_le_not_ge le_sup_left (fun k => no (le_sup_right.trans k))
    exact (finrank_lt_finrank_of_lt lt).not_ge (largest _ step)
  apply (best W).trans
  rcases stable irr fix with rfl | rfl
  · exact zero
  · exact top

end BabaiDiameter.Restriction
