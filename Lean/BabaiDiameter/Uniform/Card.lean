import BabaiDiameter.Models.Branch

/-! A projective matrix group is no larger than its ambient matrix space. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

open CFSG.Open Matrix

theorem projective {T I K : Type} [Group T] [Fintype I] [DecidableEq I] [Field K] [Finite K]
    {L : Subgroup (GL I K)} (e : T ≃* StatedProj L) :
    Nat.card T ≤ (Nat.card K)^(Fintype.card I)^2 := by
  let j : L → Matrix I I K := fun x => x.val.val
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Units.ext h)
  rw [Nat.card_congr e.toEquiv]
  apply (Nat.card_le_card_of_surjective (QuotientGroup.mk' ((StatedScalars I K).subgroupOf L))
    (QuotientGroup.mk'_surjective _)).trans
  apply (Nat.card_le_card_of_injective j hj).trans
  change Nat.card (I → I → K) ≤ _
  rw [Nat.card_fun,Nat.card_fun,← pow_mul,Nat.card_eq_fintype_card (α:=I),sq]

theorem cap {T I K : Type} [Group T] [Fintype I] [DecidableEq I] [Field K] [Finite K]
    {L : Subgroup (GL I K)} (e : T ≃* StatedProj L)
    (hc : Nat.card K = q) (ld : Fintype.card I ≤ 3*n) :
    Nat.card T ≤ q^(9*n^2) := by
  subst q
  refine (projective e).trans (Nat.pow_le_pow_right Nat.card_pos ?_)
  exact (Nat.pow_le_pow_left ld 2).trans_eq (by ring)

end BabaiDiameter.Uniform
