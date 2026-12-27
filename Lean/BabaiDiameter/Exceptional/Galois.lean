import BabaiDiameter.Exceptional.Branches

/-! Choosing fields of cardinality q and its diagram powers. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti

theorem fields (q : PrimePower) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card^m ∧
      ∃ σ : K →+* K, ∀ x, σ x = x^q.card := by
  let : Fact q.p.Prime := ⟨q.prime_p⟩
  let K := GaloisField q.p (q.exponent*m)
  refine ⟨K,inferInstance,inferInstance,?_,iterateFrobenius K q.p q.exponent,?_⟩
  · exact (GaloisField.card _ _ (Nat.mul_ne_zero q.exponent_pos.ne' hm.ne')).trans
      (pow_mul _ _ _)
  intro x
  rw [iterateFrobenius_def,PrimePower.card_def]

theorem ground (q : PrimePower) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card := by
  obtain ⟨K,_,_,size,_⟩ := fields q (m:=1) (by decide)
  rw [pow_one] at size
  exact ⟨K,inferInstance,inferInstance,size⟩

end BabaiDiameter.Exceptional
