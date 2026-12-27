import BabaiDiameter.Layers.Series

/-! Three subgroups modulo a normal subgroup, with a doubling corollary. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem three {A B D N : Subgroup G} [N.Normal]
    (p : ⁅⁅B,D⁆,A⁆ ≤ N) (q : ⁅⁅D,A⁆,B⁆ ≤ N) : ⁅⁅A,B⁆,D⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have k : f.ker = N := QuotientGroup.ker_mk' _
  rw [← k,← Subgroup.map_eq_bot_iff,map_commutator,map_commutator] at p q ⊢
  exact commutator_commutator_eq_bot_of_rotate p q

theorem double {J N : Subgroup G} (A : Subgroup G) [N.Normal]
    (p : ⁅J,⁅J,A⁆⁆ ≤ N) : ⁅⁅J,J⁆,A⁆ ≤ N := by
  apply three
  · rwa [commutator_comm _ J]
  · rw [commutator_comm A J,commutator_comm _ J]
    exact p

def iter (J : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | n+1 => ⁅J,iter J n⁆

variable (J : Subgroup G) [J.Normal]

instance iter_normal (i : ℕ) : (iter J i).Normal := by
  induction i with
  | zero => rw [iter]; infer_instance
  | succ i ih => rw [iter]; exact commutator_normal _ _

theorem jump (i n : ℕ) : ⁅term J i,iter J n⁆ ≤ iter J (n+2^i) := by
  induction i generalizing n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [succ,pow_succ,mul_two,← Nat.add_assoc]
    exact double _ ((commutator_mono le_rfl (ih n)).trans (ih (n+2^i)))

theorem power (i : ℕ) : term J i ≤ iter J (2^i-1) := by
  induction i with
  | zero => exact le_top
  | succ i ih =>
    have p : 0 < (2:ℕ)^i := by positivity
    rw [succ,pow_succ,mul_two,show 2^i+2^i-1 = (2^i-1)+2^i by omega]
    exact (commutator_mono le_rfl ih).trans (jump J i (2^i-1))


end BabaiDiameter.Layers
