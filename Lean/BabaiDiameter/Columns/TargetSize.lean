import BabaiDiameter.Columns.Automorphism
import BabaiDiameter.Layers.Order

/-! Order and permutation degree of the product of the column automorphism groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

open Finset
open Real (log log_le_log log_mul log_pow exp_half exp_log add_one_le_exp log_le_sub_one_of_pos log_prod)

theorem log_aut [Finite H] (p : 0 < n) (le : Nat.card H ≤ 2*n^2) :
    log (Nat.card (MulAut H)) ≤ 64*n := by
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have a := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)
  have d : 0 < (n:ℝ) := zero_lt_one.trans_le y
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),log_pow,
    Nat.cast_ofNat] at a
  have e := add_one_le_exp (log n / 2)
  rw [exp_half,exp_log d] at e
  have r : log (Nat.card H) ≤ 4*Real.sqrt n := by
    linarith only [a,e,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (Layers.automorphisms H).trans
  linarith only [pow_le_pow_left₀ (Layers.card_log H) r 2,Real.sq_sqrt d.le,d]

namespace Setting
variable [Fintype J] (h : Setting V s Y D M e π χ)
include h

theorem finite_target (w : Window V s Y D T) : Finite (Target χ T) := by
  have i : ∀ j, Finite (colGroup χ j T) := h.finite w
  infer_instance

theorem target_size (w : Window V s Y D T) :
    log (Nat.card (Target χ T)) ≤ 64*Fintype.card I := by
  have f : ∀ j, Finite (colGroup χ j T) := h.finite w
  rw [Target,Nat.card_pi,Nat.cast_prod,log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  apply (sum_le_sum (s:=univ) fun j _ => log_aut (dim_pos h.onto j) (h.order w j)).trans
  rw [← mul_sum,← Nat.cast_sum,dim_sum]

theorem degree (w : Window V s Y D T) :
    Nat.card (Σ j, colGroup χ j T) ≤ 2*Fintype.card I^2 := by
  have f : ∀ j, Finite (colGroup χ j T) := h.finite w
  rw [Nat.card_sigma]
  exact h.total w

end Setting

end BabaiDiameter.Columns
