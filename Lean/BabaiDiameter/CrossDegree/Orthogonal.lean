import BabaiDiameter.CrossDegree.Polarized
import Maroti.Orthogonal.Heisenberg

/-! Two orthogonal hyperbolic pairs supply the required polarized subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Maroti CFSG.ClassicalGroups.Orthogonal CFSG.Assembly.LowTwoRank
  CFSG.LieType.Universal.Spin QuadraticMap

theorem orthogonal {K V G : Type} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [Finite V] [Group G] {d q n : ℕ} (a : Sections.Degree G d)
    {Q : QuadraticForm K V} (e : G ≃* ProjElementary Q)
    (nd : (polarBilin Q).Nondegenerate) {P R : HypPair Q} (h : P.Orth R)
    (c : Nat.card K = q) (size : Nat.card V = q ^ (n + 4)) :
    q^n ≤ d^2 := by
  have data := polarizedHeisenbergData_projElementary nd h
  rw [← card_orthHeisSubmodule_eq_pow h c (c ▸ Nat.card_pos (α:=K)) size]
  exact polarized (a.equiv e.symm) _ _ _ _ data.Y_add data.z_add data.z_eq_one
    data.comm_X_Y data.B_surj_right

end BabaiDiameter.CrossDegree
