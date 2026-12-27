import BabaiDiameter.PrimitiveAction.Quotient

/-! Small centralizer in a faithful transitive action and the abelian minimal normal case. -/
set_option autoImplicit false
namespace BabaiDiameter.PrimitiveAction
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}

variable [Finite G] [M.Normal]

theorem centralizer_size (gen : A ⊔ M = ⊤) (core : A.normalCore = ⊥) :
    Nat.card (centralizer (M : Set G)) ≤ A.index := by
  rw [index_eq_card]
  apply Nat.card_le_card_of_injective (fun x : centralizer (M : Set G) => (x.val : G ⧸ A))
  intro x y e
  have c := (centralizer (M : Set G)).mul_mem
    ((centralizer (M : Set G)).inv_mem x.property) y.property
  have k : x.val⁻¹ * y.val ∈ A.normalCore := by
    apply Primitive.tested gen (QuotientGroup.eq.mp e)
    intro d hd
    have z := commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp c d hd).symm
    rw [z]
    exact A.one_mem
  exact Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (core.le k)))

theorem abelian (m : IsCoatom A) (gen : A ⊔ M = ⊤) (core : A.normalCore = ⊥)
    (ab : IsMulCommutative M) : log (Nat.card G) ≤ 4 * log A.index^2 := by
  have c := centralizer_size gen core
  have b := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective
    (le_centralizer_iff_isMulCommutative.mpr ab))
  have l := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (b.trans c))
  let f := MulAut.conjNormal (G:=G) (H:=M)
  have k : Nat.card f.ker ≤ A.index := by unfold f; rw [Socle.ker_conj]; exact c
  have a : Nat.card G ≤ A.index * Nat.card (MulAut M) := by
    rw [← f.ker.card_mul_index,index_ker]
    exact Nat.mul_le_mul k (Subgroup.card_le_card_group _)
  have e := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr a)
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr index_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at e
  have v : 1/2 ≤ log A.index := Vtlean.NonVN.half_le_log_two.trans
    (log_le_log (by norm_num) (by exact_mod_cast two_index m.1))
  nlinarith only [pow_le_pow_left₀ (card_log M) l 2,e,automorphisms M,v]

end BabaiDiameter.PrimitiveAction
