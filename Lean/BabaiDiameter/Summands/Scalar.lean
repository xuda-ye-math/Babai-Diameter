import BabaiDiameter.Sections.Singleton
import BabaiDiameter.Sections.Remainder

/-! A perfect group acting by scalars must fix every vector. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}

def Stable (ρ : Representation ℂ G V) (A : Subgroup G) (W : Submodule ℂ V) : Prop :=
  ∀ g ∈ A, ∀ w ∈ W, ρ g w ∈ W

def FreeOfFixed (ρ : Representation ℂ G V) (A : Subgroup G) : Prop :=
  ∀ x : V, (∀ g ∈ A, ρ g x = x) → x = 0

theorem non_scalar [Group.IsPerfect A] (ne : W ≠ ⊥) (s : Stable ρ A W) (f : FreeOfFixed ρ A) :
    ∃ g ∈ A, ¬ ∃ z : ℂ, ∀ w ∈ W, ρ g w = z • w := by
  by_contra! scalar
  let K : Subgroup G := {
    carrier := {g | ∀ w ∈ W, ρ g w = w}
    one_mem' := by intro w _; rw [map_one]; rfl
    mul_mem' := by
      intro a b ha hb w hw
      rw [map_mul,mul_apply_eq_comp,hb w hw,ha w hw]
    inv_mem' := by
      intro a ha w hw
      calc
        ρ a⁻¹ w = ρ a⁻¹ (ρ a w) := by rw [ha w hw]
        _ = w := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl }
  have inc : ⁅A,A⁆ ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy w hw
    obtain ⟨c,ec⟩ := scalar x hx
    obtain ⟨d,ed⟩ := scalar y hy
    let v := ρ (x⁻¹*y⁻¹) w
    have m : v ∈ W := s _ (A.mul_mem (A.inv_mem hx) (A.inv_mem hy)) w hw
    have t : ρ x (ρ y v) = ρ y (ρ x v) := by
      rw [ed _ m,ec _ m,map_smul,map_smul,ec _ m,ed _ m,smul_comm]
    rw [commutatorElement_def,mul_assoc (x*y),map_mul,map_mul,mul_apply_eq_comp,
      mul_apply_eq_comp,t,← mul_apply_eq_comp,← map_mul]
    unfold v
    rw [← mul_apply_eq_comp,← map_mul,show y*x*(x⁻¹*y⁻¹)=1 by group,map_one]; rfl
  rw [commutator_eq_self] at inc
  exact ne (bot_unique (fun w hw => by rw [Submodule.mem_bot]; exact f w fun _ h => inc h w hw))

end BabaiDiameter.Summands
