import BabaiDiameter.Flags.Descending

/-! Pairing a column flag and a row flag by the image of an annihilator. -/
set_option autoImplicit false
namespace BabaiDiameter.Flags
open Incidence Incidence.Port Mixing Module Submodule Natural
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def Fits (D : V →ₗ[K] V) (U : Submodule K V) (W : Submodule K (Dual K V)) : Prop :=
  ∀ v ∈ W.dualCoannihilator, D v ∈ U

namespace Fits
variable {D E : V →ₗ[K] V} {U U' C : Submodule K V} {W W' R : Submodule K (Dual K V)}

theorem top (D : V →ₗ[K] V) (W : Submodule K (Dual K V)) : Fits D ⊤ W :=
  fun _ _ => mem_top

theorem whole (D : V →ₗ[K] V) (U : Submodule K V) : Fits D U ⊤ := by
  intro v hv
  rw [dualCoannihilator_top,mem_bot] at hv
  rw [hv,map_zero]
  exact U.zero_mem

theorem zero (f : Fits D ⊥ ⊥) : D = 0 := by
  ext v
  exact f v (by rw [dualCoannihilator_bot]; exact mem_top)

theorem sum (a : Fits D U W) (b : Fits E U' W') : Fits (D+E) (U ⊔ U') (W ⊔ W') := by
  intro v hv
  rw [dualCoannihilator_sup_eq,mem_inf] at hv
  exact add_mem_sup (a v hv.1) (b v hv.2)

theorem neg (a : Fits D U W) : Fits (-D) U W := fun v hv => U.neg_mem (a v hv)

theorem merge [FiniteDimensional K V] (step : W' ≤ W) (base : Fits D C R)
    (a : Fits D U W') (b : Fits D U' W) :
    Fits D (U' ⊔ (C ⊓ U)) (W' ⊔ (R ⊓ W)) := by
  intro v hv
  rw [dualCoannihilator_sup_eq,Subspace.dualCoannihilator_inf,mem_inf] at hv
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp hv.2
  have h : u ∈ W'.dualCoannihilator := by
    simpa using W'.dualCoannihilator.sub_mem hv.1 (dualCoannihilator_anti step hw)
  rw [map_add,add_comm]
  exact add_mem_sup (b w hw) ⟨base u hu,a u h⟩

end Fits


end BabaiDiameter.Flags
