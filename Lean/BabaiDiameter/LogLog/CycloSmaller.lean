import BabaiDiameter.LogLog.CycloOrder
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! Smaller orders are charged together to a power of the order n. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem product_dvd {s t : Finset ℕ} (f g : ℕ → R) (u : ℕ → ℕ)
    (into : ∀ a ∈ s, u a ∈ t) (inj : Set.InjOn u s)
    (each : ∀ a ∈ s, f a ∣ g (u a)) :
    (∏ a ∈ s, f a) ∣ ∏ a ∈ t, g a := by
  apply (prod_dvd_prod_of_dvd f (fun a => g (u a)) each).trans
  rw [← prod_image inj]
  exact prod_dvd_prod_of_subset _ _ _ (image_subset_iff.mpr into)

theorem value_product {n : ℕ} (hn : 0 < n) :
    (∏ a ∈ n.divisors.erase 1, eval 1 (cyclotomic a R)) = n := by
  rw [← eval_prod,prod_cyclotomic_eq_geom_sum hn,eval_geom_sum,one_geom_sum]

variable [IsDomain R] {z : R} {n a h k : ℕ}

theorem primitive_factor (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    (z - 1)^n.totient ∣ eval 1 (cyclotomic n R) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz,eval_prod,← hz.card_primitiveRoots,← prod_const]
  apply prod_dvd_prod_of_dvd
  intro v hv
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_primitiveRoots hn).mp hv).pow_eq_one
  rw [eval_sub,eval_X,eval_C,← neg_sub (z^i) 1]
  exact dvd_neg.mpr (by simpa only [one_pow] using sub_dvd_pow_sub_pow z 1 i)

omit [IsDomain R] in
theorem value_dvd (a : ℕ) (z : R) : eval z (cyclotomic a R) ∣ z^a - 1 := by
  obtain ⟨q,hq⟩ := cyclotomic.dvd_X_pow_sub_one a R
  use eval z q
  rw [← eval_mul,← hq,eval_sub,eval_pow,eval_X,eval_one]

theorem smaller_factor (hn : 0 < n) (hz : IsPrimitiveRoot z n) (ha : a ∣ n)
    (bound : a * k ≤ n * h) :
    (eval z (cyclotomic a R)) ^ k ∣ (eval 1 (cyclotomic (n/a) R)) ^ (2*h) := by
  have ap := Nat.pos_of_dvd_of_pos ha hn
  have bp := Nat.div_pos (Nat.le_of_dvd hn ha) ap
  have d := (pow_dvd_pow_of_dvd (value_dvd a z) (n/a).totient).trans
    (primitive_factor bp (hz.pow_of_dvd ap.ne' ha))
  by_cases hex : ∃ p : ℕ, p.Prime ∧ ∃ r : ℕ, p^r = n/a
  · obtain ⟨p,hp,r,eq⟩ := hex
    have le : k ≤ n/a * h := Nat.le_of_mul_le_mul_left
      (by rw [← mul_assoc,Nat.mul_div_cancel' ha]; exact bound) ap
    have bh : n/a ≤ 2*(n/a).totient := by rw [← eq]; exact twice_totient_prime_pow hp
    have hi : k ≤ (n/a).totient * (2*h) := by
      rw [← mul_assoc,mul_comm _ 2]
      exact le.trans (Nat.mul_le_mul_right _ bh)
    apply dvd_trans (pow_dvd_pow _ hi)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd d _
  · have u : IsUnit (eval z (cyclotomic a R)) := by
      have val : eval 1 (cyclotomic (n/a) R) = 1 :=
        eval_one_cyclotomic_not_prime_pow fun hp r eq => hex ⟨_,hp,r,eq⟩
      rw [val] at d
      exact isUnit_of_dvd_one ((dvd_pow_self _ (Nat.totient_pos.mpr bp).ne').trans d)
    exact (u.pow _).dvd

theorem smaller_product (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    {s : Finset ℕ} (idx : ∀ a ∈ s, a ∣ n ∧ a ≠ n) {k : ℕ → ℕ}
    (bounds : ∀ a ∈ s, a*k a ≤ n*h) :
    (∏ a ∈ s, (eval z (cyclotomic a R))^(k a)) ∣ (n:R)^(2*h) := by
  have into (a) (ha : a ∈ s) : n/a ∈ n.divisors.erase 1 := by
    obtain ⟨d,ne⟩ := idx a ha
    refine mem_erase.mpr ⟨?_,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd d,hn.ne'⟩⟩
    intro bad
    exact ne (by simpa only [bad,mul_one] using Nat.mul_div_cancel' d)
  have inj : Set.InjOn (fun a => n/a) s := by
    intro a ha b hb eq
    exact (Nat.div_div_self (idx a ha).1 hn.ne').symm.trans
      ((congrArg (fun x => n/x) eq).trans (Nat.div_div_self (idx b hb).1 hn.ne'))
  convert product_dvd _ (fun b => eval 1 (cyclotomic b R) ^ (2*h)) (fun a => n/a)
    into inj (fun a ha => smaller_factor hn hz (idx a ha).1 (bounds a ha)) using 1
  rw [prod_pow,value_product hn]

end BabaiDiameter.LogLog.Cyclo
