import BabaiDiameter.Coordinates.Inner

/-! Changing coordinates by a short word and taking its commutator with an inner action. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable [Finite P]

theorem rotate (ha : a ∈ V.sets s) (hv : v ∈ (base V q).sets t)
    (p : 0 ≤ s) (m : 0 ≤ t) : q a v ∈ (base V q).sets (2*s+t) := by
  obtain ⟨b,u,l⟩ := mem.mp hv
  refine mem.mpr ⟨_,V.conjugate p m ha u,inner_id.mpr ?_⟩
  ext x
  rw [map_mul,map_mul,inner_id.mp l,MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,
    map_mul,map_mul,map_inv,← MulAut.mul_apply,mul_inv_cancel,MulAut.one_apply,map_inv]
  rfl

theorem bracket (ha : a ∈ V.sets s) (hv : v ∈ (base V q).sets t)
    (p : 0 ≤ s) (m : 0 ≤ t) : q a v*v⁻¹ ∈ (base V q).sets (2*s+2*t) := by
  apply (base V q).mono (by linarith : 2*s+t+t ≤ 2*s+2*t)
  exact (base V q).mul (by positivity) m (rotate ha hv p m) ((base V q).inv hv)

theorem project [Finite G] (hv : v ∈ (base V q).sets s) (f : P →* G) :
    f v ∈ (balls V q f).sets s := by
  obtain ⟨b,u,l⟩ := mem.mp hv
  exact mem.mpr ⟨_,u,l.project f⟩

theorem generate [Finite G] (gen : Subgroup.closure ((base V q).sets s : Set P) = ⊤)
    (onto : Function.Surjective f) :
    Subgroup.closure ((balls V q f).sets s : Set G) = ⊤ := by
  apply top_unique
  rw [← map_top_of_surjective f onto,← gen,MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨v,u,rfl⟩
  exact project u f

end BabaiDiameter.Coordinates
