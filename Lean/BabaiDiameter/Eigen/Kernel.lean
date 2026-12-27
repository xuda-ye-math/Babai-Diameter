import BabaiDiameter.Layers.Rotate
import BabaiDiameter.Length.Small

/-! Two steps suffice for the kernel of the action modulo the scalar center. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
variable {G : Type*} [Group G]

open Subgroup
open scoped commutatorElement
variable {D Z J : Subgroup G}

theorem kernel_step (cover : centralizer (D : Set G) ≤ D)
    (z : Z ≤ center G) (h : ⁅J,D⁆ ≤ Z) : Layers.term J 2 = ⊥ := by
  have q : ⁅J,⁅J,D⁆⁆ = ⊥ := by
    apply commutator_eq_bot_iff_le_centralizer.mpr
    intro g _
    exact mem_centralizer_iff.mpr fun d hd => (mem_center_iff.mp (z (h hd)) g).symm
  have r := commutator_eq_bot_iff_le_centralizer.mp (bot_unique (Layers.double D q.le))
  exact commutator_eq_bot_iff_le_centralizer.mpr
    (r.trans (centralizer_le (SetLike.coe_subset_coe.mpr (r.trans cover))))

theorem action_kernel [Z.Normal] [D.Normal]
    [n : (D.map (QuotientGroup.mk' Z)).Normal]
    (cover : centralizer (D : Set G) ≤ D) (z : Z ≤ center G) :
    Layers.term ((MulAut.conjNormal (H:=D.map (QuotientGroup.mk' Z))).comp
      (QuotientGroup.mk' Z)).ker 2 = ⊥ := by
  let p := QuotientGroup.mk' Z
  apply kernel_step cover z
  apply commutator_le.mpr
  intro g hg d hd
  have x : p d ∈ D.map p := ⟨d,hd,rfl⟩
  have eq : MulAut.conjNormal (H:=D.map p) (p g) = 1 := MonoidHom.mem_ker.mp hg
  have t : p g * p d * (p g)⁻¹ = p d :=
    congrArg (fun u : MulAut (D.map p) => (u ⟨_,x⟩).val) eq
  apply (QuotientGroup.eq_one_iff _).mp
  change p ⁅g,d⁆ = 1
  rw [map_commutatorElement,commutatorElement_def,t,mul_inv_cancel]

end BabaiDiameter.Eigen
