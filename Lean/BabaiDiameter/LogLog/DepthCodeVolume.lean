import BabaiDiameter.LogLog.DepthBits

/-! A weighted count of binary strings. A matching coordinate contributes
64 and a differing coordinate contributes 1. The resulting volume bound
uses only natural powers, including the extra factor for leaf indices. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
variable {r i t : ℕ}

theorem distance_symm (w z : Bits r) : distance w z = distance z w := by
  unfold distance
  congr 1
  exact Finset.filter_congr fun _ _ => ne_comm

theorem distance_triangle (w z u : Bits r) :
    distance w u ≤ distance w z + distance z u := by
  unfold distance
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro j h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union] at h ⊢
  by_cases t : w j = z j
  · exact .inr (t ▸ h)
  exact .inl t

theorem distance_cons (a b : Bool) (w z : Bits r) :
    distance (Fin.cons a w : Bits (r+1)) (Fin.cons b z) =
      distance w z + if a=b then 0 else 1 := by
  have eq {n : ℕ} (x y : Bits n) :
      distance x y = ∑ j, if x j ≠ y j then (1:ℕ) else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
    rfl
  rw [eq,eq,Fin.sum_univ_succ,add_comm]
  simp only [Fin.cons_zero,Fin.cons_succ,ne_eq,ite_not]

namespace Code

def weight (w z : Bits r) := ∏ j, if w j = z j then (64:ℕ) else 1

theorem exact_weight (w z : Bits r) : weight w z * 64^distance w z = 64^r := by
  rw [weight,← Finset.prod_filter (fun j => w j = z j) (fun _ => (64:ℕ)),
    Finset.prod_const,distance,← pow_add]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => w j = z j)
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [h]

theorem total (w : Bits r) : ∑ z, weight w z = 65^r := by
  let f (j : Fin r) (a : Bool) := if w j = a then (64:ℕ) else 1
  have h (j : Fin r) : ∑ a, f j a = 65 := by
    rw [Fintype.sum_bool]
    unfold f
    cases w j <;> decide
  change ∑ z : Bits r, ∏ j, f j (z j) = 65^r
  rw [← Fintype.prod_sum f]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem bound (w : Bits r) (S : Finset (Bits r)) (sub : ∀ z ∈ S, distance w z ≤ 2*t) :
    S.card * 64^r ≤ 64^(2*t) * 65^r := by
  calc
    _ = ∑ _z ∈ S, 64^r := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ ∑ z ∈ S, 64^(2*t) * weight w z := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← exact_weight w z,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (sub z hz))
    _ ≤ ∑ z, 64^(2*t) * weight w z :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by rw [← Finset.mul_sum,total]

theorem volume (fit : 10^5*(i+t) ≤ r) (w : Bits r) (S : Finset (Bits r))
    (sub : ∀ z ∈ S, distance w z ≤ 2*t) : (S.card * 2^i)^8 ≤ 2^r := by
  have h : S.card * 2^i * 64^r ≤ 2^(i + 6*(2*t)) * 65^r := by
    rw [mul_comm S.card,mul_assoc,pow_add,pow_mul (2:ℕ) 6,mul_assoc]
    exact Nat.mul_le_mul_left _ (bound w S sub)
  have e : (i + 6*(2*t))*16 ≤ r := by omega
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [← pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (64^r:ℕ)^16)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left h 16).trans
  rw [mul_pow,← pow_mul (2:ℕ) _ 16]
  calc
    _ ≤ 2^r * (65^r)^16 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e)
    _ = (2 * 65^16)^r := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm r]
    _ ≤ (2^2 * 64^16)^r := Nat.pow_le_pow_left (by decide) r
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm 2 r,mul_comm 16 r]

end Code
end BabaiDiameter.LogLog.Depth
