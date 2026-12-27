import BabaiDiameter.OrbitSize.Spanning
import BabaiDiameter.Basic

/-! Displacement subspaces of linear automorphisms. -/
set_option autoImplicit false
namespace BabaiDiameter.Natural
open Module Submodule
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  (ρ : H →* (V ≃ₗ[K] V))

def delta (x : H) : V →ₗ[K] V := (ρ x).toLinearMap - LinearMap.id

def moved (x : H) : Submodule K V := LinearMap.range (delta ρ x)

noncomputable def weight (x : H) : ℝ := finrank K (moved ρ x)

theorem delta_apply (x : H) (v : V) : delta ρ x v = ρ x v - v := rfl

theorem delta_ne {x : H} (hx : ρ x ≠ 1) : ∃ v : V, delta ρ x v ≠ 0 := by
  by_contra! no
  apply hx
  ext v
  exact sub_eq_zero.mp (no v)

theorem delta_form {x : H} (hx : ρ x ≠ 1) :
    ∃ φ : V →ₗ[K] K, φ.comp (delta ρ x) ≠ 0 := by
  obtain ⟨v,hv⟩ := delta_ne ρ hx
  by_contra! no
  apply hv
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  exact LinearMap.congr_fun (no φ) v

theorem reverse (x : H) (v : V) : ρ x (ρ x⁻¹ v) = v := by
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

theorem moved_mul (x y : H) : moved ρ (x*y) ≤ moved ρ x ⊔ moved ρ y := by
  rintro _ ⟨v,rfl⟩
  refine mem_sup.mpr ⟨delta ρ x (ρ y v),⟨_,rfl⟩,delta ρ y v,⟨_,rfl⟩,?_⟩
  simp only [delta_apply,map_mul,mul_apply_eq_comp]
  abel

theorem moved_inv (x : H) : moved ρ x⁻¹ = moved ρ x := by
  have le (y : H) : moved ρ y⁻¹ ≤ moved ρ y := by
    rintro _ ⟨v,rfl⟩
    refine ⟨-ρ y⁻¹ v,?_⟩
    rw [delta_apply,map_neg,reverse,delta_apply]
    abel
  exact le_antisymm (le x) (by simpa using le x⁻¹)

theorem moved_conj (g x : H) :
    moved ρ (g*x*g⁻¹) = (moved ρ x).map (ρ g).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨delta ρ x (ρ g⁻¹ v),⟨_,rfl⟩,?_⟩
    change ρ g _ = _
    simp only [delta_apply,map_sub,reverse,map_mul,mul_apply_eq_comp]
  · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    refine ⟨ρ g v,?_⟩
    change _ = ρ g _
    rw [delta_apply,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right,
      map_mul,mul_apply_eq_comp,delta_apply,map_sub]

end BabaiDiameter.Natural
