import BabaiDiameter.FactorAction.Detection

/-! The induced permutation of the nonabelian simple factors. -/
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

variable [Finite ι] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))

noncomputable def dest (f : MulAut (∀ i, T i)) (i : ι) :=
  Classical.choose (exists_route na f i)

theorem dest_route (f : MulAut (∀ i, T i)) (i : ι) : Route f i (dest na f i) :=
  Classical.choose_spec (exists_route na f i)

theorem dest_mul (f g : MulAut (∀ i, T i)) (i : ι) :
    dest na (f*g) i = dest na f (dest na g i) :=
  (dest_route na _ _).unique ((dest_route na f _).mul (dest_route na g i))

theorem dest_one (i : ι) : dest na 1 i = i :=
  (dest_route na _ _).unique (Route.one _ _)

noncomputable def permutation : MulAut (∀ i, T i) →* Equiv.Perm ι where
  toFun f := {
    toFun := dest na f
    invFun := dest na f⁻¹
    left_inv := fun x => by rw [← dest_mul,inv_mul_cancel,dest_one]
    right_inv := fun x => by rw [← dest_mul,mul_inv_cancel,dest_one] }
  map_one' := Equiv.Perm.ext (dest_one na)
  map_mul' f g := Equiv.Perm.ext (dest_mul na f g)

theorem fixed_iff : permutation na f i = i ↔ Route f i i := by
  change dest na f i = i ↔ _
  exact ⟨fun e => by simpa only [e] using dest_route na f i,(dest_route na f i).unique⟩

theorem inner_fixed : (MulAut.conj : (∀ i, T i) →* _).range ≤ (permutation na).ker := by
  rintro _ ⟨x,rfl⟩
  exact MonoidHom.mem_ker.mpr (Equiv.Perm.ext fun i => (fixed_iff na).mpr (Route.conj _ i))

end BabaiDiameter.FactorAction
