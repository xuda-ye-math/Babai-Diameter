import BabaiDiameter.Observe.Columns

/-! The three mixed prefix and suffix differences telescope to the observed difference. -/
set_option autoImplicit false
namespace BabaiDiameter.Observe
open Incidence Incidence.Port Mixing Module Submodule Natural Flags
variable {b : ℕ} {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

variable (ρ : H →* (V ≃ₗ[K] V)) (y z g : Port → H)

theorem split (i : Port) :
    changeBasis ρ (front y g i) (rear z g i) (diff ρ (y i) (z i)) =
      diff ρ (front y g i * y i * back z g i) (front y g i * z i * back z g i) := by
  simp only [changeBasis,rear,inv_inv,diff,map_mul,mul_sub,sub_mul]

theorem telescope (eq : product y g = product z g) :
    let D := fun i => changeBasis ρ (front y g i) (rear z g i) (diff ρ (y i) (z i))
    D first + D middle + D last = 0 := by
  have a : front y g first * y first * back z g first =
      front y g middle * z middle * back z g middle := by simp [front,back,letter,mul_assoc]
  have b : front y g middle * y middle * back z g middle =
      front y g last * z last * back z g last := by simp [front,back,letter,mul_assoc]
  have c : front y g last * y last * back z g last =
      front y g first * z first * back z g first := by
    have u : back z g last = back y g last := rfl
    have v : front y g first = front z g first := rfl
    rw [u,v,Incidence.factor,Incidence.factor,eq]
  simp only [split,a,b,c]
  unfold diff
  abel


end BabaiDiameter.Observe
