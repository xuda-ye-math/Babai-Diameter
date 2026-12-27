import BabaiDiameter.Uniform.Classical
import BabaiDiameter.CrossDegree.Orthogonal

/-! The degree inequality for the odd orthogonal family. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassicalDegree
open CFSG.Open Matrix BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f : ℕ}

open CFSG.ClassicalGroups.Orthogonal CFSG.Assembly.LowTwoRank
  CFSG.LieType.Universal.Spin QuadraticMap

theorem odd (h : StatedClassicalModel G .POmegaOdd n p f) : Growth G n (p^f) := by
  obtain ⟨⟨hp,hf,hn,hp2⟩,K,_,_,cK,⟨j⟩⟩ := h
  change 3 ≤ n at hn
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := Maroti.charP_of_card_eq hp hf cK
  have h2 : (2 : K) ≠ 0 := Maroti.two_ne_zero_of_charP p hp2
  let e : G ≃* ProjElementary (quadOdd n K) :=
    j.trans (statedProjEquiv (coe_quadOdd n K) (commutator_orthogonalGroup_quadOdd h2 hn))
  let P : HypPair (quadOdd n K) := oddPair K ⟨0,by omega⟩
  let R : HypPair (quadOdd n K) := oddPair K ⟨1,by omega⟩
  have pr : P.Orth R := oddPair_orth (by simp [Fin.ext_iff])
  have size : Nat.card (Fin n ⊕ Fin n ⊕ Unit → K) = (p^f)^((2*n-3)+4) := by
    rw [Nat.card_fun,cK]
    congr 1
    simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    omega
  apply of_square
  intro k a
  apply (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) (show n ≤ 2*n-3 by omega)).trans
  exact CrossDegree.orthogonal a e (nondegenerate_polarBilin_quadOdd n K h2) pr cK size

end BabaiDiameter.ClassicalDegree
