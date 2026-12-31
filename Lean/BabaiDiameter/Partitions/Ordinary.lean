import BabaiDiameter.Partitions.Bound
import BabaiDiameter.Primitive.Permutations
import BabaiDiameter.Detection.Limits

/-! Costs of permutations, automorphisms and columns for a soluble group. -/
set_option autoImplicit false
namespace BabaiDiameter.Partitions
open Finset
open Real (log log_le_log log_mul log_pow log_nonneg log_le_sub_one_of_pos)
variable {G α β K : Type*} [Group G] {A B : Finset G} {s Y τ U : ℝ}
  {V : BallSystem G} {f : G → α} {P : G → Prop}
open TestingRows Columns Phases Blocks
open scoped commutatorElement
variable {I J : Type*} [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J}
  {D L : Subgroup G} {χ : J → G → ℂˣ} {T R : Set G}
variable [DecidableEq J] (h : Setting V s Y D M e π χ)
  (w : Common V s Y D χ T R)

variable [Fintype J]

theorem column_price {n m : ℕ} (p : 0 < m) (le : m ≤ 2*n^2) (u : 0 < n) :
    log m ≤ 3*n := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr u
  have b := log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr le)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),
    log_pow,Nat.cast_ofNat] at b
  linarith only [b,log_le_sub_one_of_pos np,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),np]

include h

theorem columns [Finite G] (a : A.Nonempty) (p : ∀ x ∈ A, Row V s Y D π T x) :
    cost A (profile χ T) ≤ 3*Fintype.card I := by
  obtain ⟨Z,le,m⟩ := pool h T
  let k : A → ∀ j, Z j := fun x j => ⟨_,m x (p x x.2) j⟩
  have t : cost A (profile χ T) ≤ log (Nat.card (∀ j, Z j)) :=
    restrict a k (fun _ _ e => funext fun j => congrArg Subtype.val (congrFun e j))
  obtain ⟨x,r⟩ := a
  have pos (j) : 0 < (Z j).card := card_pos.mpr ⟨_,m _ (p _ r) j⟩
  apply t.trans
  rw [Nat.card_pi,Nat.cast_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (pos j).ne')]
  apply (sum_le_sum (s:=univ) fun j _ => column_price (pos j) (le j) (dim_pos h.onto j)).trans
  rw [← mul_sum,← Nat.cast_sum,dim_sum]

theorem target (a : A.Nonempty) :
    cost A (w.action h) ≤ 64*Fintype.card I := by
  have := h.finite_target w.small
  exact (restrict a (fun x => w.action h x) (fun _ _ p => p)).trans (h.target_size w.small)

end BabaiDiameter.Partitions
