import BabaiDiameter.FactorAction.Route

/-! Recovering the isomorphism between a source factor and its destination. -/
set_option autoImplicit false
namespace BabaiDiameter.FactorAction
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}

open scoped Classical

noncomputable def Route.hom (_a : Route f i j) : T i →* T j :=
  (Pi.evalMonoidHom T j).comp (f.toMonoidHom.comp (MonoidHom.mulSingle T i))

theorem Route.apply (a : Route f i j) (u : ∀ i, T i) : a.hom (u i) = f u j :=
  a.ext (Pi.mulSingle_eq_same i (u i))

theorem Route.left (a : Route f i j) (x : T i) : a.inv.hom (a.hom x) = x := by
  obtain ⟨v,rfl⟩ := Coordinates.onto T i x
  change a.inv.hom (a.hom (v i)) = v i
  rw [a.apply,a.inv.apply,MulAut.inv_apply_self]

noncomputable def Route.iso (a : Route f i j) : T i ≃* T j where
  toFun := a.hom
  map_mul' := map_mul _
  invFun := a.inv.hom
  left_inv := a.left
  right_inv := by
    intro y
    obtain ⟨v,rfl⟩ := Coordinates.onto T j y
    change a.hom (a.inv.hom (v j)) = v j
    rw [a.inv.apply,a.apply,MulAut.apply_inv_self]

theorem Route.eval (a : Route f i j) (u : ∀ i, T i) : a.iso (u i) = f u j := a.apply u

noncomputable def action (q : G →* MulAut (∀ i, T i)) {i : ι} (h : ∀ x, Route (q x) i i) :
    G →* MulAut (T i) where
  toFun x := (h x).iso
  map_one' := by
    apply MulEquiv.ext
    intro y
    obtain ⟨v,rfl⟩ := Coordinates.onto T i y
    change (h 1).iso (v i) = v i
    rw [Route.eval,map_one,MulAut.one_apply]
  map_mul' x y := by
    apply MulEquiv.ext
    intro z
    obtain ⟨v,rfl⟩ := Coordinates.onto T i z
    change (h (x*y)).iso (v i) = (h x).iso ((h y).iso (v i))
    rw [Route.eval,Route.eval,Route.eval,map_mul,MulAut.mul_apply]

theorem action_apply (h : ∀ x, Route (q x) i i) (x : G) (u : ∀ i, T i) :
    action q h x (u i) = q x u i := Route.eval _ _

end BabaiDiameter.FactorAction
