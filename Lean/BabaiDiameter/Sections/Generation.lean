import BabaiDiameter.Sections.Relative

/-! Short generators and short relations in an arbitrary subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}
  {V : BallSystem G} {s r X Y : ℝ}

open Layers
variable [Finite G]

omit [Finite G] in
theorem generate [Fintype W] (ok : Controlled V s W) (sn : 0 ≤ s) :
    Generating (V.restrict W) ((V.restrict W).sets s) s (log (Nat.card W)) := by
  refine ⟨le_rfl,sn,fun _ h => h,?_⟩
  obtain ⟨S,rfl,h⟩ := ok
  apply top_unique
  rw [← Subgroup.closure_preimage_eq_top S]
  exact Subgroup.closure_mono fun _ hx => V.mem_restrict.mpr (h hx)

theorem kernel_central (ok : Controlled V s W) (sn : 0 ≤ s)
    (lift : ∀ z ∈ W.map q, ∃ w ∈ V.sets s, w ∈ W ∧ q w = z)
    (c : ∀ x ∈ V.sets (3*s), x ∈ W → q x = 1 → x ∈ centralizer (W : Set G)) :
    Central q W := by
  let : Fintype W := Fintype.ofFinite _
  let f := q.comp W.subtype
  have a : Lifts.Lift (V.restrict W) s f.rangeRestrict := by
    intro z
    obtain ⟨x,hx⟩ := z.property
    obtain ⟨w,h,m,e⟩ := lift z.val ⟨x.val,x.property,hx⟩
    exact ⟨⟨w,m⟩,V.mem_restrict.mpr h,Subtype.ext e⟩
  obtain ⟨T,eq,small⟩ := a.controlled (generate ok sn)
  have sub : f.rangeRestrict.ker ≤ (centralizer (W : Set G)).comap W.subtype := by
    rw [← eq]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have m : x ∈ f.rangeRestrict.ker := eq ▸ Subgroup.subset_closure hx
    exact c x.val (V.mem_restrict.mp (small hx)) x.property
      (congrArg Subtype.val (MonoidHom.mem_ker.mp m))
  rintro x ⟨hx,m⟩
  exact sub (show (⟨x,m⟩ : W) ∈ f.rangeRestrict.ker from
    MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx)))

end BabaiDiameter.Sections
