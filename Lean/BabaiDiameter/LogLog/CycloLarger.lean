import BabaiDiameter.LogLog.CycloSmaller

/-! All multiples of n can be paid for at once using h factorial.
At stage i, the product for the newly needed divisors divides i. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset
variable {R : Type*} [CommRing R] [IsDomain R] {z : R} {n i h : ℕ}

theorem value_quotient (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hi : 0 < i) :
    (∏ a ∈ (n*i).divisors \ n.divisors, eval z (cyclotomic a R)) = (i:R) := by
  have ne : (X:R[X]) ^ n - 1 ≠ 0 := by
    intro eq
    have bad := congrArg (eval 0) eq
    simp [hn.ne'] at bad
  have eq : (∏ a ∈ (n*i).divisors \ n.divisors, cyclotomic a R) =
      ∑ j ∈ range i, ((X:R[X]) ^ n) ^ j := by
    apply mul_left_cancel₀ ne
    rw [X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd R
      (dvd_mul_right _ _) (Nat.mul_pos hn hi).ne', mul_geom_sum, pow_mul]
  rw [← eval_prod,eq]
  change evalRingHom z _ = _
  rw [map_sum]
  simp only [coe_evalRingHom,eval_pow,eval_X,hz.pow_eq_one,one_geom_sum]

theorem factorial_bound (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    {s : Finset ℕ} (idx : ∀ a ∈ s, n ∣ a ∧ a ≠ n) (h : ℕ) :
    (∏ a ∈ s, eval z (cyclotomic a R) ^ (h / (a/n))) ∣ (h.factorial:R) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have factor (a : ℕ) :
        eval z (cyclotomic a R) ^ ((h+1)/(a/n)) =
          eval z (cyclotomic a R) ^ (h/(a/n)) *
            (if a/n ∣ h+1 then eval z (cyclotomic a R) else 1) := by
      rw [Nat.succ_div,pow_add]
      split <;> simp
    have sub : s.filter (fun a => a/n ∣ h+1) ⊆ (n*(h+1)).divisors \ n.divisors := by
      intro a ha
      obtain ⟨mem,div⟩ := mem_filter.mp ha
      obtain ⟨d,ne⟩ := idx a mem
      refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨?_,(Nat.mul_pos hn (Nat.succ_pos h)).ne'⟩,?_⟩
      · exact (Nat.mul_div_cancel' d) ▸ (mul_dvd_mul_left n div)
      · exact fun bad => ne (Nat.dvd_antisymm (Nat.mem_divisors.mp bad).1 d)
    have d := prod_dvd_prod_of_subset _ _ (fun a => eval z (cyclotomic a R)) sub
    rw [value_quotient hn hz (Nat.succ_pos h)] at d
    simp_rw [factor]
    rw [prod_mul_distrib,← prod_filter,Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(h+1) : R)]
    exact mul_dvd_mul ih d

theorem larger_product (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    {s : Finset ℕ} (idx : ∀ a ∈ s, 0 < a ∧ n ∣ a ∧ a ≠ n) {k : ℕ → ℕ}
    (bounds : ∀ a ∈ s, a*k a ≤ n*h) :
    (∏ a ∈ s, eval z (cyclotomic a R) ^ (k a)) ∣ (h.factorial:R) := by
  apply dvd_trans _ (factorial_bound hn hz (fun a ha => (idx a ha).2) h)
  apply prod_dvd_prod_of_dvd
  intro a ha
  obtain ⟨pa,d,_⟩ := idx a ha
  apply pow_dvd_pow
  rw [Nat.le_div_iff_mul_le (Nat.div_pos (Nat.le_of_dvd pa d) hn)]
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [mul_comm (k a),← mul_assoc,Nat.mul_div_cancel' d]
  exact bounds a ha

end BabaiDiameter.LogLog.Cyclo
