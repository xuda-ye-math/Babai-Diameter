import BabaiDiameter.Flags.Recover

/-! The difference of two letters satisfies a column constraint from the first and a row constraint from the second. -/
set_option autoImplicit false
namespace BabaiDiameter.Observe
open Incidence Incidence.Port Mixing Module Submodule Natural Flags
variable {b : ℕ} {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

variable (ρ : H →* (V ≃ₗ[K] V))

def diff (x y : H) : Module.End K V := endHom ρ x - endHom ρ y

def col (x : H) := moved ρ x
def row (x : H) := moved (dual ρ) x⁻¹

theorem ann {x : H} {v : V} (hv : v ∈ (row ρ x).dualCoannihilator) : ρ x v = v := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h := (mem_dualCoannihilator _).mp hv (delta (dual ρ) x⁻¹ φ) ⟨_,rfl⟩
  change φ (ρ (x⁻¹)⁻¹ v) - φ v = 0 at h
  rw [inv_inv] at h
  rwa [map_sub]

theorem constrained (x y : H) : Fits (diff ρ x y) (col ρ x) (row ρ y) := by
  intro v hv
  change ρ x v - ρ y v ∈ _
  rw [ann ρ hv]
  exact ⟨v,rfl⟩

theorem diff_eq {x y : H} (inj : Function.Injective ρ) (h : diff ρ x y = 0) : x = y := by
  apply inj
  apply LinearEquiv.toLinearMap_injective
  exact sub_eq_zero.mp h


end BabaiDiameter.Observe
