import BabaiDiameter.Columns.Common

/-! Induction and extensionality using the specified generating columns. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

def generator (χ : J → G → ℂˣ) (j : J) {T : Set G} (a : T) : colGroup χ j T :=
  ⟨_,column_mem χ j a.property⟩

omit [DecidableEq J] in
theorem generate (P : colGroup χ j T → Prop)
    (letters : ∀ x : T, P (generator χ j x))
    (one : P 1) (mul : ∀ u v, P u → P v → P (u*v)) (inv : ∀ u, P u → P u⁻¹)
    (a : colGroup χ j T) : P a := by
  apply Subgroup.closure_induction (k:=column χ j T '' T) (p:=fun u hu => P ⟨u,hu⟩)
    _ one _ _ a.property
  · rintro _ ⟨x,c,rfl⟩
    exact letters ⟨x,c⟩
  · exact fun x y hx hy => mul ⟨x,hx⟩ ⟨y,hy⟩
  · exact fun x hx => inv ⟨x,hx⟩

omit [DecidableEq J] in
theorem ext {f g : colGroup χ j T →* H}
    (eq : ∀ a : T, f (generator χ j a) = g (generator χ j a)) : f = g := by
  apply MonoidHom.ext
  exact generate (fun v => f v = g v) eq (by rw [map_one,map_one])
    (fun u v a b => by rw [map_mul,map_mul,a,b])
    (fun u a => by rw [map_inv,map_inv,a])

omit [DecidableEq J] in
theorem closed (f : colGroup χ j T →* H) (K : Subgroup H)
    (p : ∀ a : T, f (generator χ j a) ∈ K) (v : colGroup χ j T) : f v ∈ K :=
  generate (fun v => f v ∈ K) p (by rw [map_one]; exact K.one_mem)
    (fun u v a b => by rw [map_mul]; exact K.mul_mem a b)
    (fun u a => by rw [map_inv]; exact K.inv_mem a) v

end BabaiDiameter.Columns
