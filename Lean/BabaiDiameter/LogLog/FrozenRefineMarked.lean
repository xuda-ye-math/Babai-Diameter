import BabaiDiameter.LogLog.FrozenRefineAction
import BabaiDiameter.LogLog.FrozenSplit

/-! Restriction of the differences and transfer of the derived-series bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}

theorem restrict_diff [Finite G] {T : Finset G} {c : G → C}
    (small : ∀ x ∈ T, x ∈ V.sets 1) (eq : H = Subgroup.closure (diff T c)) :
    ∃ D : Finset H, (∀ x ∈ D, x.val ∈ V.sets 2) ∧ H.subtype '' (D : Set H) = diff T c := by
  let _ := Fintype.ofFinite H
  let D := Finset.univ.filter (fun x : H => x.val ∈ diff T c)
  have mem (x : H) : x ∈ D ↔ x.val ∈ diff T c := by simp [D]
  refine ⟨D,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,b,hb,_,e⟩ := (mem x).mp hx
    rw [← e]
    exact V.mono (by norm_num : (1:ℝ)+1 ≤ 2)
      (V.diff zero_le_one zero_le_one (small a ha) (small b hb))
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem y).mp hy
    · intro hx
      have h : x ∈ H := eq.symm ▸ Subgroup.subset_closure hx
      exact ⟨⟨x,h⟩,(mem _).mpr hx,rfl⟩

variable (norm : H ≤ Subgroup.normalizer (B : Set G))
  (τ : FreeGroup (Fin n) →* H)

theorem fixes_marked {y : Additive B} (fix : ∀ u, induced norm τ u y = y)
    {N : Subgroup (conjugation norm).range} (image : ((actionHom norm).comp τ).range = N)
    {h : H} (mem : actionHom norm h ∈ N) :
    h.val ∈ Subgroup.centralizer {y.toMul.val} := by
  rw [← image] at mem
  obtain ⟨u,hu⟩ := mem
  have e : conjugation norm (τ u) = conjugation norm h := congrArg Subtype.val hu
  have he : h.val⁻¹ * y.toMul.val * h.val = y.toMul.val := by
    have z := fix u
    unfold induced at z
    rw [e] at z
    rw [← right_value norm h y,z]
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at he
  exact Subgroup.mem_centralizer_singleton_iff.mpr he.symm

theorem term_central {E : Set G} {W : Set H} {y : Additive B}
    {N : Subgroup (conjugation norm).range} (image : ((actionHom norm).comp τ).range = N)
    (term : Layers.term ((Subgroup.closure W).map (actionHom norm)) j ≤ N)
    (sub : E ⊆ H.subtype '' W) (fix : ∀ u, induced norm τ u y = y) :
    Layers.term (Subgroup.closure E) j ≤ Subgroup.centralizer {y.toMul.val} := by
  apply (Layers.mono (Subgroup.closure_mono sub) j).trans
  rw [← MonoidHom.map_closure,← Layers.map]
  rw [← Layers.map] at term
  rintro _ ⟨h,hh,rfl⟩
  exact fixes_marked norm τ fix image (term ⟨h,hh,rfl⟩)

end BabaiDiameter.LogLog.Frozen
