import BabaiDiameter.FactorAction.Reduction
import BabaiDiameter.Coordinates.Diameter
import BabaiDiameter.Sections.Quotient

/-! Identifying a normal image consisting of inner automorphisms. -/
set_option autoImplicit false
namespace BabaiDiameter.InnerKernel
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}
open FactorAction Retention
variable {δ : G →* MulAut H}

theorem exists_lift (center : Subgroup.center H = ⊥) (b : B ≤ inner δ) :
    ∃ p : B →* H, ∀ x : B, MulAut.conj (p x) = δ x.val := by
  let c := MonoidHom.ofInjective (Coordinates.faithful center)
  let a := (δ.comp B.subtype).codRestrict (inn H) (fun x => b x.property)
  refine ⟨c.symm.toMonoidHom.comp a,fun x => ?_⟩
  exact congrArg Subtype.val (c.apply_symm_apply (a x))

theorem normal [B.Normal] {p : B →* H} (center : Subgroup.center H = ⊥)
    (h : inn H ≤ δ.range) (e : ∀ x : B, MulAut.conj (p x) = δ x.val) : p.range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ a
  obtain ⟨y,hy⟩ := h (show MulAut.conj a ∈ inn H from ⟨a,rfl⟩)
  refine ⟨⟨_,Subgroup.Normal.conj_mem _ x.property y⟩,Coordinates.faithful center ?_⟩
  rw [e]
  change δ (y*x.val*y⁻¹) = _
  rw [map_mul,map_mul,map_inv,hy,← e,map_mul,map_mul,map_inv]

theorem lift_ker {p : B →* H} (center : Subgroup.center H = ⊥)
    (e : ∀ x : B, MulAut.conj (p x) = δ x.val) : p.ker = δ.ker.subgroupOf B := by
  ext x
  change p x = 1 ↔ δ x.val = 1
  rw [← e,← (Coordinates.faithful center).eq_iff (a := p x) (b := 1),map_one]

end BabaiDiameter.InnerKernel
