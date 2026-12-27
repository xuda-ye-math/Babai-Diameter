import BabaiDiameter.Socle.Characteristic

/-! Normal subgroups inside a minimal normal subgroup are normalized by the whole socle. -/
set_option autoImplicit false
namespace BabaiDiameter.Socle
open Subgroup
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B D N : Subgroup G}

theorem stabilized (a : Layers.Minimal A) (B : Subgroup A) [B.Normal] :
    soc G ≤ Subgroup.normalizer (B.map A.subtype : Set G) := by
  apply test
  intro D d
  by_cases e : D = A
  · subst D
    apply le_normalizer_iff.mpr
    rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨_,Subgroup.Normal.conj_mem y hy ⟨x,hx⟩,rfl⟩
  exact (commute d a e).trans ((centralizer_le (SetLike.coe_subset_coe.mpr
    (map_subtype_le B))).trans (centralizer_le_normalizer _))

theorem simple (gen : soc G = ⊤) (a : Layers.Minimal A) : IsSimpleGroup A := by
  have := A.nontrivial_iff_ne_bot.mpr a.nonzero
  constructor
  intro B n
  by_cases nz : B = ⊥
  · exact .inl nz
  have m : (B.map A.subtype).Normal :=
    normalizer_eq_top_iff.mp (top_unique (gen.ge.trans (stabilized a B)))
  have t := a.minimal _ m (map_subtype_le B) (map_ne A.subtype_injective nz)
  right
  apply map_injective A.subtype_injective
  rw [Subgroup.map_top,range_subtype]
  exact (map_subtype_le _).antisymm t

theorem nonabelian (gen : soc G = ⊤) (cen : Subgroup.center G = ⊥)
    (a : Layers.Minimal A) : ¬ IsMulCommutative A := by
  intro ab
  have h : soc G ≤ centralizer (A : Set G) := by
    apply test
    intro D d
    by_cases e : D = A
    · subst D
      exact le_centralizer_iff_isMulCommutative.mpr ab
    exact commute d a e
  apply a.nonzero
  apply bot_unique
  rw [← cen]
  intro x hx
  refine Subgroup.mem_center_iff.mpr (fun y => ?_)
  have f := gen.ge.trans h (Subgroup.mem_top y)
  exact (mem_centralizer_iff.mp f x hx).symm

end BabaiDiameter.Socle
