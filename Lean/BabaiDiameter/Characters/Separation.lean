import BabaiDiameter.Characters.Action
import BabaiDiameter.Layers.Elementary

/-! An invariant nonzero space of characters separates a minimal normal subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Characters
open Module Submodule
variable {A G K : Type*} [Group A] [Group G] [Field K]

open Subgroup
variable {D : Subgroup G} [D.Normal] {U : Submodule K (D → K)}
  (sub : U ≤ space D K) (h : Eigen.Invariant (act MulAut.conjNormal K) U)

include sub
def commonKernel : Subgroup D where
  carrier := {d | ∀ f ∈ U, f d = 0}
  one_mem' f hf := at_one (sub hf)
  mul_mem' {a b} x y f hf := by rw [sub hf a b,x f hf,y f hf,zero_add]
  inv_mem' {a} x f hf := by rw [at_inv (sub hf),x f hf,neg_zero]

include h
theorem normal : ((commonKernel sub).map D.subtype).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  refine ⟨MulAut.conjNormal g x,?_,rfl⟩
  intro f hf
  have e := hx _ (h.mem g⁻¹ hf)
  rw [act_apply,map_inv,inv_inv] at e
  exact e

theorem test (m : Layers.Minimal D) (nz : U ≠ ⊥) {x : D}
    (hx : ∀ f ∈ U, f x = 0) : x = 1 := by
  have z : (commonKernel sub).map D.subtype = ⊥ := by
    by_contra k
    have le := m.minimal _ (normal sub h) (fun _ ⟨d,_,e⟩ => e ▸ d.property) k
    obtain ⟨f,hf,nf⟩ := U.ne_bot_iff.mp nz
    apply nf
    funext d
    obtain ⟨y,hy,eq⟩ := le d.property
    have e : y = d := Subtype.ext eq
    exact e ▸ hy f hf
  have mem : x.val ∈ (commonKernel sub).map D.subtype := ⟨x,hx,rfl⟩
  rw [z] at mem
  exact Subtype.ext (Subgroup.mem_bot.mp mem)

theorem central (m : Layers.Minimal D) (nz : U ≠ ⊥) :
    (Eigen.onSpace _ h).ker ≤ centralizer (D : Set G) := by
  intro g hg
  apply mem_centralizer_iff.mpr
  intro d hd
  let a : D := ⟨d,hd⟩
  let b := (MulAut.conjNormal g)⁻¹ a
  have eq : b = a := by
    apply mul_inv_eq_one.mp
    apply test sub h m nz
    intro f hf
    have e : f b = f a :=
      congrArg (fun t : U ≃ₗ[K] U => (t ⟨f,hf⟩).val a) (MonoidHom.mem_ker.mp hg)
    rw [sub hf b _,at_inv (sub hf),e,add_neg_cancel]
  have t : g⁻¹*d*g = d := by
    unfold b at eq
    rw [← map_inv] at eq
    have e := congrArg Subtype.val eq
    rw [MulAut.conjNormal_apply,inv_inv] at e
    exact e
  exact (mul_left_cancel (a:=g⁻¹) (by rw [← mul_assoc,t,inv_mul_cancel_left]))

end BabaiDiameter.Characters
