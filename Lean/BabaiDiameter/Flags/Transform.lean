import BabaiDiameter.Flags.Annihilator

/-! Left and right changes of coordinates preserve a pair of flag constraints. -/
set_option autoImplicit false
namespace BabaiDiameter.Flags
open Incidence Incidence.Port Mixing Module Submodule Natural
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable (ρ : H →* (V ≃ₗ[K] V))

def changeBasis (x y : H) (D : Module.End K V) : Module.End K V :=
  endHom ρ x * D * endHom ρ y⁻¹

theorem change_apply (x y : H) (D : Module.End K V) (v : V) :
    changeBasis ρ x y D v = ρ x (D (ρ y⁻¹ v)) := rfl

theorem change_add (x y : H) (D E : Module.End K V) :
    changeBasis ρ x y (D+E) = changeBasis ρ x y D + changeBasis ρ x y E := by
  simp only [changeBasis,mul_add,add_mul]

theorem change_change (x y u w : H) (D : Module.End K V) :
    changeBasis ρ x y (changeBasis ρ u w D) = changeBasis ρ (x*u) (y*w) D := by
  simp only [changeBasis,mul_inv_rev,map_mul,mul_assoc]

theorem change_cancel (x y : H) (D : Module.End K V) :
    changeBasis ρ x⁻¹ y⁻¹ (changeBasis ρ x y D) = D := by
  rw [change_change,inv_mul_cancel,inv_mul_cancel]
  simp [changeBasis]

theorem Fits.change {D : Module.End K V} {U : Submodule K V} {W : Submodule K (Dual K V)}
    (h : Fits D U W) (x y : H) :
    Fits (changeBasis ρ x y D) (act ρ x U) (act (dual ρ) y W) := by
  intro v hv
  rw [transport] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  change ρ x (D (ρ y⁻¹ (ρ y w))) ∈ _
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  exact ⟨_,h w hw,rfl⟩


end BabaiDiameter.Flags
