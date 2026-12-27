import BabaiDiameter.Classes.Cover
import BabaiDiameter.Sections.Normal

/-! Inner actions on quotient coordinates and the corresponding length balls. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

def Inner (q : H →* MulAut P) (f : P →* G) (a : H) (x : G) : Prop :=
  ∀ v, f (q a v) = x*f v*x⁻¹

theorem identity (q : H →* MulAut P) (f : P →* G) : Inner q f 1 1 :=
  fun v => by rw [map_one,MulAut.one_apply,one_mul,inv_one,mul_one]

theorem Inner.mul (p : Inner q f a x) (h : Inner q f b y) : Inner q f (a*b) (x*y) := by
  intro v
  rw [map_mul,MulAut.mul_apply,p,h]
  group

theorem Inner.inv (p : Inner q f a x) : Inner q f a⁻¹ x⁻¹ := by
  intro v
  have h := p (q a⁻¹ v)
  rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at h
  conv_rhs => rw [h]
  group

theorem inner_id : Inner q (MonoidHom.id P) a v ↔ q a = MulAut.conj v :=
  ⟨fun h => MulEquiv.ext h,fun h _ => DFunLike.congr_fun h _⟩

theorem Inner.project (p : Inner q (MonoidHom.id P) a v) (f : P →* G) :
    Inner q f a (f v) := by
  intro u
  rw [inner_id.mp p,MulAut.conj_apply,map_mul,map_mul,map_inv]

noncomputable def balls (V : BallSystem H) (q : H →* MulAut P) (f : P →* G)
    [Finite G] : BallSystem G := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let A r := univ.filter (fun x : G => ∃ a ∈ V.sets r, Inner q f a x)
  have mem {x r} : x ∈ A r ↔ ∃ a ∈ V.sets r, Inner q f a x := by simp [A]
  refine ⟨A,fun h => mem.mpr ⟨1,V.one h,identity _ _⟩,?_,?_,?_⟩
  · intro r x p
    obtain ⟨a,k,h⟩ := mem.mp p
    exact mem.mpr ⟨_,V.inv k,h.inv⟩
  · intro r s le x p
    obtain ⟨a,k,h⟩ := mem.mp p
    exact mem.mpr ⟨_,V.mono le k,h⟩
  · intro r s x y m n p u
    obtain ⟨a,k,h⟩ := mem.mp p
    obtain ⟨b,l,i⟩ := mem.mp u
    exact mem.mpr ⟨_,V.mul m n k l,h.mul i⟩

theorem mem [Finite G] : x ∈ (balls V q f).sets s ↔ ∃ a ∈ V.sets s, Inner q f a x := by
  classical
  simp [balls]

noncomputable abbrev base (V : BallSystem H) (q : H →* MulAut P) [Finite P] :=
  balls V q (MonoidHom.id P)

end BabaiDiameter.Coordinates
