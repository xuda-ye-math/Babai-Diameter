import BabaiDiameter.ClassSize.Preimage

/-! Simultaneously avoid all inverse images indexed by nonzero triples. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule Finset OrbitSize
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K]

theorem avoid (U : Submodule K V) (M : K × K × K → V →ₗ[K] V)
    (large : ∀ p, p ≠ 0 → finrank K U + 4 ≤ finrank K (LinearMap.range (M p))) :
    ∃ v : V, ∀ p, p ≠ 0 → M p v ∉ U := by
  classical
  let : Fintype V := @Fintype.ofFinite _ (finiteSpace K V)
  let B := (univ : Finset (K × K × K)).erase 0
  let W := fun p => points (U.comap (M p))
  let q := Fintype.card K
  let n := finrank K V
  have hq : 1 < q := Fintype.one_lt_card
  have hn : 4 ≤ n := by
    have le := (large (1,0,0) (by simp)).trans (LinearMap.range _).finrank_le
    unfold n
    omega
  have small (p) (hp : p ∈ B) : (W p).card ≤ q^(n-4) := by
    unfold W
    rw [card_points]
    apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq)
    have hi := large p (mem_erase.mp hp).1
    have lo := preimage_rank (M p) U
    unfold n
    omega
  have bound := card_biUnion_le_card_mul B W _ small
  have bc : B.card ≤ q^3 := by
    apply (card_le_univ _).trans_eq
    rw [Fintype.card_prod,Fintype.card_prod]
    unfold q
    ring
  have tiny : (B.biUnion W).card < (univ : Finset V).card := by
    apply (bound.trans (Nat.mul_le_mul_right _ bc)).trans_lt
    rw [← pow_add,card_univ,Module.card_fintype (finBasis K V),Fintype.card_fin]
    apply pow_lt_pow_right₀ hq
    unfold n at hn
    omega
  obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card tiny
  refine ⟨v,fun p hp hv => out (mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨hp,mem_univ _⟩,?_⟩)⟩
  exact mem_points.mpr hv

end BabaiDiameter.ClassSize
