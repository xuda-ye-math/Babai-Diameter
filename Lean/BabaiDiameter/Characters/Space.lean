import BabaiDiameter.Layers.Order
import BabaiDiameter.OrbitSize.Spanning

/-! The space of additive characters and its dimension via a set of generators. -/
set_option autoImplicit false
namespace BabaiDiameter.Characters
open Module Submodule
variable {A G K : Type*} [Group A] [Group G] [Field K]

def space (A K : Type*) [Group A] [Field K] : Submodule K (A → K) where
  carrier := {f | ∀ x y, f (x*y) = f x + f y}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g h k x y
    simp only [Pi.add_apply,h x y,k x y]; abel
  smul_mem' := by
    intro a f h x y
    simp only [Pi.smul_apply,h x y,smul_add]

variable {f : A → K} (hf : f ∈ space A K)
include hf
theorem at_one : f 1 = 0 := by
  have e := hf 1 1
  rw [one_mul] at e
  exact (add_left_cancel (a:=f 1) (e.symm.trans (add_zero _).symm))

theorem at_inv (x : A) : f x⁻¹ = -f x := by
  have e := hf x⁻¹ x
  rw [inv_mul_cancel,at_one hf] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem on_generators {T : Set A} (gen : Subgroup.closure T = ⊤) (zero : ∀ x ∈ T, f x = 0) :
    f = 0 := by
  ext x
  have mem : x ∈ Subgroup.closure T := gen.symm ▸ Subgroup.mem_top _
  change f x = 0
  induction mem using Subgroup.closure_induction with
  | mem a ha => exact zero a ha
  | one => exact at_one hf
  | mul a b _ _ h k => rw [hf a b,h,k,add_zero]
  | inv a _ h => rw [at_inv hf,h,neg_zero]

omit hf in
theorem dimension [Finite A] {U : Submodule K (A → K)} (sub : U ≤ space A K) :
    (finrank K U:ℝ) ≤ 2 * Real.log (Nat.card A) := by
  obtain ⟨S,gen,le⟩ := Layers.generators A
  let φ : U →ₗ[K] (S → K) :=
    { toFun := fun v x => v.val x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    have eq := LinearMap.mem_ker.mp hv
    exact Subtype.ext (on_generators (sub v.property) gen fun x hx => congrFun eq ⟨x,hx⟩)
  have le' := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at le'
  exact (Nat.cast_le.mpr le').trans le

end BabaiDiameter.Characters
