import BabaiDiameter.Uniform.Classical
import BabaiDiameter.CrossDegree.Unitary

/-! Witt change of basis transfers the antidiagonal estimate to the stated model. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassicalDegree
open CFSG.Open Matrix BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f : ℕ}

open Maroti CFSG.LieType.BorelTits CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

theorem psu (h : StatedClassicalModel G .PSU n p f) : Growth G n (p^f) := by
  obtain ⟨⟨hp,hf,hn,_⟩,K,_,_,c,⟨j⟩⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := charP_of_card_sq c
  change 3 ≤ n at hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  let σ := unitaryInvolution K p f
  have hs : IsUnitaryInvolution σ := isUnitaryInvolution_unitaryInvolution c
  obtain ⟨P,eq⟩ := exists_wittMatrix c (m+2)
  let e : G ≃* StatedProj (SU σ (m+2)) :=
    (j.trans (Unitary.statedProjEqEquiv (SUid_eq_statedSU c (m+2)).symm)).trans
      (Unitary.statedProjConjEquiv P eq).symm
  apply of_middle (Nat.pow_pos hp.pos) hn
  intro k v
  rw [Nat.add_sub_cancel]
  have l := CrossDegree.unitary hs (v.equiv e.symm)
  rw [c] at l
  exact (Nat.pow_le_pow_left (Nat.le_self_pow (by decide : 2 ≠ 0) _) _).trans l

end BabaiDiameter.ClassicalDegree
