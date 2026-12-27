import BabaiDiameter.Uniform.Classical
import BabaiDiameter.CrossDegree.Orthogonal

/-! The degree inequality for the plus orthogonal family. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassicalDegree
open CFSG.Open Matrix BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f : ℕ}

open CFSG.ClassicalGroups.Orthogonal CFSG.Assembly.LowTwoRank
  CFSG.LieType.Universal.Spin QuadraticMap

theorem plus (h : StatedClassicalModel G .POmegaPlus n p f) : Growth G n (p^f) := by
  obtain ⟨⟨hp,_,hn⟩,K,_,_,cK,⟨j⟩⟩ := h
  change 4 ≤ n at hn
  let e : G ≃* ProjElementary (quadPlus n K) :=
    j.trans (statedProjEquiv (coe_quadPlus n K) (commutator_orthogonalGroup_quadPlus (by omega)))
  let P : HypPair (quadPlus n K) := plusPair K ⟨0,by omega⟩
  let R : HypPair (quadPlus n K) := plusPair K ⟨1,by omega⟩
  have pr : P.Orth R := plusPair_orth (by simp [Fin.ext_iff])
  have size : Nat.card (Fin n ⊕ Fin n → K) = (p^f)^((2*n-4)+4) := by
    rw [Nat.card_fun,cK]
    congr 1
    simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
    omega
  apply of_square
  intro k a
  apply (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) (show n ≤ 2*n-4 by omega)).trans
  exact CrossDegree.orthogonal a e (nondegenerate_polarBilin_quadPlus n K) pr cK size

end BabaiDiameter.ClassicalDegree
