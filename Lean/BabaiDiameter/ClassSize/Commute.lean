import BabaiDiameter.ClassSize.Separate
import BabaiDiameter.Linear.Small

/-! The class-size test in terms of actual group commutators. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule Natural RankMetric OrbitSize
open scoped commutatorElement
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : H →* (V ≃ₗ[K] V))

theorem rank_diff (x y : H) :
    rk (endHom ρ x - endHom ρ y) = weight ρ (x*y⁻¹) := by
  let D := endHom ρ x - endHom ρ y
  let E := endHom ρ (x*y⁻¹) - 1
  have e : D * endHom ρ y⁻¹ = E := by
    unfold D E
    rw [sub_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
  have d : E * endHom ρ y = D := by
    rw [← e,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  change rk D = rk E
  exact le_antisymm (d ▸ mul_right E (endHom ρ y)) (e ▸ mul_right D (endHom ρ y⁻¹))

theorem far_iff (x : H) : Far ρ x ↔
    ∃ g : H, (finrank K V:ℝ)/2^24 ≤ weight ρ ⁅g,x⁆ := by
  simp only [Far,twist_image,rank_diff,commutatorElement_def]

theorem comm_rank (g x : H) (dis : ¬ Collide ρ (moved ρ x) (moved ρ x) g) :
    weight ρ x ≤ weight ρ ⁅g,x⁆ := by
  let y := g*x*g⁻¹
  have bot : moved ρ x ⊓ moved ρ y = ⊥ := by
    apply bot_unique
    intro v hv
    obtain ⟨hx,hy⟩ := Submodule.mem_inf.mp hv
    unfold y at hy
    rw [moved_conj] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    by_cases zero : u = 0
    · rw [zero,map_zero]
      exact zero_mem _
    exact (dis ⟨⟨u,hu⟩,zero,⟨_,hx⟩,rfl⟩).elim
  have le : moved ρ x ≤ moved ρ y ⊔ moved ρ ⁅g,x⁆ := by
    have step := moved_mul ρ ⁅g,x⁆⁻¹ y
    rw [moved_inv,sup_comm,show ⁅g,x⁆⁻¹ * y = x by
      rw [commutatorElement_def]
      change (y*x⁻¹)⁻¹*y = x
      simp [mul_assoc]] at step
    exact step
  have comp := finrank_mono (sup_le le
    (le_sup_left : moved ρ y ≤ moved ρ y ⊔ moved ρ ⁅g,x⁆))
  have e := finrank_sup_add_finrank_inf_eq (moved ρ x) (moved ρ y)
  rw [bot] at e
  simp only [finrank_bot,add_zero] at e
  have u := finrank_sup_add_finrank_inf_eq (moved ρ y) (moved ρ ⁅g,x⁆)
  unfold weight
  exact Nat.cast_le.mpr (by omega)

end BabaiDiameter.ClassSize
