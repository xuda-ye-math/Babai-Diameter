import BabaiDiameter.LogLog.CycloLift

/-! Integral extraction of a leading coefficient at primitive roots. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Polynomial

namespace Cyclo
variable {D n h : ℕ}

theorem degree_product {s : Finset ℕ} {k : ℕ → ℕ}
    (bounds : ∀ a ∈ s, a*k a ≤ n*h) :
    (∏ a ∈ s, cyclotomic a ℤ ^ (k a)).natDegree ≤ s.card * (n*h) := by
  apply (natDegree_prod_le _ _).trans
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro a ha
  rw [natDegree_pow,natDegree_cyclotomic,mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.totient_le a)).trans (bounds a ha)

theorem degree_limit (D2 : 2 ≤ D) (nle : n ≤ 2*D^2) (hle : h ≤ D)
    {s : Finset ℕ} (size : s.card ≤ 2*D^2) {k : ℕ → ℕ} (bounds : ∀ a ∈ s, a*k a ≤ n*h)
    {Q : ℤ[X]} (q : Q.natDegree ≤ n) :
    ((cyclotomic n ℤ ^ (h-1) * ∏ a ∈ s, cyclotomic a ℤ ^ (k a)) * Q).natDegree ≤ 10*D^6 := by
  have p : 0 < D := by omega
  have term : (cyclotomic n ℤ ^ (h-1)).natDegree ≤ D * (2*D^2) := by
    rw [natDegree_pow,natDegree_cyclotomic]
    exact Nat.mul_le_mul (by omega) ((Nat.totient_le n).trans nle)
  have rest := (degree_product bounds).trans (Nat.mul_le_mul size (Nat.mul_le_mul nle hle))
  apply (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add term rest)) (q.trans nle))).trans
  linarith only [Nat.pow_le_pow_right p (by decide : 2 ≤ 6),
    Nat.pow_le_pow_right p (by decide : 3 ≤ 6), Nat.pow_le_pow_right p (by decide : 5 ≤ 6),
    Nat.zero_le (D^6)]

end Cyclo

open Cyclo

theorem integral_projection {D n h : ℕ} (D2 : 2 ≤ D) (hn : 1 ≤ n) (nle : n ≤ 2*D^2)
    (hh : 1 ≤ h) (hle : h ≤ D) (k : ℕ → ℕ)
    (bounds : ∀ a ∈ (Finset.Icc 1 (2*D^2)).erase n, a*k a ≤ n*h) :
    ∃ (c : ℕ) (P : ℤ[X]), 1 ≤ c ∧ c ≤ D^(30*h) ∧ P.natDegree ≤ 10*D^6 ∧
      (cyclotomic n ℤ)^(h-1) * (∏ a ∈ (Finset.Icc 1 (2*D^2)).erase n, (cyclotomic a ℤ)^(k a)) ∣ P ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
        (X-C ζ)^h ∣ P.map (Int.castRingHom ℂ) - C (c:ℂ) * (X-C ζ)^(h-1) := by
  let s := (Finset.Icc 1 (2*D^2)).erase n
  let K := ∏ a ∈ s, (cyclotomic a ℤ)^(k a)
  have idx (a) (ha : a ∈ s) : 0 < a ∧ a ≠ n := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
    exact ⟨(Finset.mem_Icc.mp mem).1,ne⟩
  have size : s.card ≤ 2*D^2 := by
    refine Finset.card_erase_le.trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  obtain ⟨Q,small,eq⟩ := short_quotient (quotient_value hn idx bounds)
  refine ⟨cost n h,(cyclotomic n ℤ ^ (h-1) * K) * Q,cost_pos hn h,cost_bound D2 nle hle,
    degree_limit D2 nle hle size bounds small,dvd_mul_right _ _,?_⟩
  intro ζ hz
  rw [mul_assoc] at eq ⊢
  exact leading_term hn hh eq hz

end BabaiDiameter.LogLog
