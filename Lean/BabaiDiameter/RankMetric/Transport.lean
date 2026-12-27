import BabaiDiameter.RankMetric.Basic

/-! Conjugation is an isometry for rank distance. -/
set_option autoImplicit false
namespace BabaiDiameter.RankMetric
open Module Natural
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
    (ρ : H →* (V ≃ₗ[K] V))

def twist (g : H) (A : End K V) := endHom ρ g * A * endHom ρ g⁻¹

theorem twist_mul (g h : H) (A : End K V) :
    twist ρ (g*h) A = twist ρ g (twist ρ h A) := by
  simp only [twist,map_mul,mul_inv_rev,mul_assoc]

theorem twist_image (g x : H) :
    twist ρ g (endHom ρ x) = endHom ρ (g*x*g⁻¹) := by rw [twist,map_mul,map_mul]

theorem twist_one (g : H) : twist ρ g 1 = 1 := by
  rw [twist,mul_one,← map_mul,mul_inv_cancel,map_one]

theorem twist_scale (g : H) (a : K) (A : End K V) :
    twist ρ g (a • A) = a • twist ρ g A := by rw [twist,mul_smul_comm,smul_mul_assoc,twist]

theorem twist_sum (g : H) (A B : End K V) :
    twist ρ g (A+B) = twist ρ g A + twist ρ g B := by
  rw [twist,mul_add,add_mul,twist,twist]

theorem twist_diff (g : H) (A B : End K V) :
    twist ρ g (A-B) = twist ρ g A - twist ρ g B := by
  rw [twist,mul_sub,sub_mul,twist,twist]

variable [FiniteDimensional K V]

theorem rk_twist (g : H) (A : End K V) : rk (twist ρ g A) = rk A := by
  have step (h : H) (B : End K V) : rk (twist ρ h B) ≤ rk B :=
    (mul_right _ _).trans (mul_left _ _)
  have rev := step g⁻¹ (twist ρ g A)
  rw [← twist_mul,inv_mul_cancel,twist,inv_one,map_one,one_mul,mul_one] at rev
  exact (step g A).antisymm rev

theorem rk_diff (g : H) (A B : End K V) :
    rk (twist ρ g A - twist ρ g B) = rk (A-B) := by rw [← twist_diff,rk_twist]

end BabaiDiameter.RankMetric
