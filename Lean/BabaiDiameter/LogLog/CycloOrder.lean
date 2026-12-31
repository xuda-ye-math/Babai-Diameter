import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! Cyclotomic degrees, reduction in positive characteristic and incomparable orders. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial

theorem twice_totient_prime_pow {p r : ℕ} (hp : p.Prime) :
    p^r ≤ 2 * (p^r).totient := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm 2]
    have := hp.two_le
    exact Nat.mul_le_mul_left _ (by omega : p ≤ 2 * (p-1))

private theorem odd_prime_power {p r : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    p ^ r ≤ (p^r).totient ^ 2 := by
  cases r with
  | zero => simp
  | succ r =>
    have le : p ≤ (p-1)^2 := by
      have := hp.two_le
      have h : 2 ≤ p-1 := by omega
      nlinarith [show p = (p-1)+1 by omega]
    rw [Nat.totient_prime_pow_succ hp, pow_succ,mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) le

private theorem totient_pair (m : ℕ) :
    m ≤ 2*m.totient^2 ∧ (¬2 ∣ m → m ≤ m.totient^2) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp
  | one => simp
  | prime_pow_mul a p n hp ha hn ih =>
    have ab := Nat.pow_le_pow_left (Nat.totient_super_multiplicative (p^n) a) 2
    rw [mul_pow] at ab
    by_cases eq : p = 2
    · subst p
      have part := (twice_totient_prime_pow (r:=n) hp).trans
        (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 2 ≠ 0) _))
      refine ⟨(Nat.mul_le_mul part (ih.2 ha)).trans ?_,fun no => False.elim ?_⟩
      · rw [mul_assoc]
        exact Nat.mul_le_mul_left 2 ab
      · exact no (dvd_mul_of_dvd_left (dvd_pow_self 2 hn.ne') _)
    have part := odd_prime_power (r:=n) hp eq
    refine ⟨(Nat.mul_le_mul part ih.1).trans ?_,fun no => ?_⟩
    · rw [mul_left_comm]
      exact Nat.mul_le_mul_left 2 ab
    · exact (Nat.mul_le_mul part (ih.2 (fun h => no (dvd_mul_of_dvd_right h _)))).trans ab

theorem totient_bound (m : ℕ) : m ≤ 2*m.totient^2 := (totient_pair m).1

theorem degree_bound (m : ℕ) :
    m ≤ 2*(cyclotomic m ℚ).natDegree^2 := by
  rw [natDegree_cyclotomic]
  exact totient_bound m

theorem order_reduction {R : Type*} [CommRing R] [IsDomain R] {p m : ℕ}
    [Fact p.Prime] [CharP R p] (hm : 0 < m) {z : R} (hz : (cyclotomic m R).IsRoot z) :
    IsPrimitiveRoot z (m / p ^ m.factorization p) := by
  let _ := NeZero.of_not_dvd R (Nat.not_dvd_ordCompl (Fact.out : p.Prime) hm.ne')
  apply (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=p) (k:=m.factorization p)).mp
  rwa [Nat.ordProj_mul_ordCompl_eq_self]

theorem comparable {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {z : R} (a : (cyclotomic m R).IsRoot z) (b : (cyclotomic n R).IsRoot z) : m ∣ n ∨ n ∣ m := by
  obtain ⟨p,hp⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R p with h | rfl
  · let _ := Fact.mk h
    have eq := (order_reduction (p:=p) hm a).unique (order_reduction (p:=p) hn b)
    suffices p^m.factorization p * (m / p^m.factorization p) ∣
        p^n.factorization p * (n / p^n.factorization p) ∨
        p^n.factorization p * (n / p^n.factorization p) ∣
        p^m.factorization p * (m / p^m.factorization p) by
      simpa only [Nat.ordProj_mul_ordCompl_eq_self] using this
    rw [eq]
    rcases le_total (m.factorization p) (n.factorization p) with le | le
    · exact Or.inl (mul_dvd_mul (Nat.pow_dvd_pow p le) dvd_rfl)
    · exact Or.inr (mul_dvd_mul (Nat.pow_dvd_pow p le) dvd_rfl)
  · let _ := CharP.charP_to_charZero R
    exact Or.inl (dvd_of_eq (((isRoot_cyclotomic_iff_charZero hm).mp a).unique
      ((isRoot_cyclotomic_iff_charZero hn).mp b)))

theorem eval_unit {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {z : R} (hz : IsPrimitiveRoot z n) (mn : ¬m ∣ n) (nm : ¬n ∣ m) :
    IsUnit ((cyclotomic m R).eval z) := by
  by_contra bad
  obtain ⟨I,hi,le⟩ := Ideal.exists_le_maximal _
    (mt Ideal.span_singleton_eq_top.mp bad)
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have a : (cyclotomic m (R ⧸ I)).IsRoot (f z) := by
    rw [IsRoot.def,cyclotomic.eval_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.mem_span_singleton_self _))
  have b : (cyclotomic n (R ⧸ I)).IsRoot (f z) := by
    rw [IsRoot.def,cyclotomic.eval_apply,show eval z (cyclotomic n R) = 0 from
      hz.isRoot_cyclotomic hn, map_zero]
  exact (comparable hm hn a b).elim mn nm

end BabaiDiameter.LogLog.Cyclo
