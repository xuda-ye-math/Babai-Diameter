import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! Two binary polynomials with identical counts in every residue class
produce a short integral common multiple. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog
open Polynomial Finset

namespace Cyclo
variable {D R : ℕ}

def binary (s : Finset (Fin D)) : ℤ[X] := ∑ j ∈ s, X ^ j.val

theorem binary_degree (s : Finset (Fin D)) (hd : 0 < D) : (binary s).natDegree < D := by
  have h : (binary s).natDegree ≤ D - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [natDegree_X_pow]
    omega
  omega

theorem binary_coeff (s : Finset (Fin D)) (i : Fin D) :
    (binary s).coeff i.val = if i ∈ s then 1 else 0 := by
  simp only [binary,finsetSum_coeff,coeff_X_pow,← Fin.ext_iff]
  exact sum_ite_eq _ _ (fun _ => 1)

theorem binary_injective : Function.Injective (binary (D:=D)) := by
  intro s t eq
  ext i
  have aux := congrArg (fun p : ℤ[X] => p.coeff i.val) eq
  rw [binary_coeff,binary_coeff] at aux
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a,b] at aux ⊢

theorem difference_coeff (s t : Finset (Fin D)) (hd : 0 < D) (j : ℕ) :
    |(binary s - binary t).coeff j| ≤ 1 := by
  rw [coeff_sub]
  by_cases lt : j < D
  · let i : Fin D := ⟨j,lt⟩
    change |(binary s).coeff i.val - (binary t).coeff i.val| ≤ 1
    rw [binary_coeff,binary_coeff]
    split <;> split <;> norm_num
  · rw [coeff_eq_zero_of_natDegree_lt ((binary_degree s hd).trans_le (not_lt.mp lt)),
      coeff_eq_zero_of_natDegree_lt ((binary_degree t hd).trans_le (not_lt.mp lt))]
    norm_num

def residue (a : Fin R) (i : Fin D) : Fin R :=
  ⟨i.val % (a.val + 1),(Nat.mod_lt _ (Nat.succ_pos _)).trans_le a.isLt⟩

def score (s : Finset (Fin D)) (j : Fin R × Fin R) : Fin (D+1) :=
  ⟨(s.filter fun i => residue j.1 i = j.2).card,Nat.lt_succ_of_le
    (by simpa only [Fintype.card_fin] using (card_le_univ (s.filter fun i => residue j.1 i = j.2)))⟩

theorem binary_remainder (s : Finset (Fin D)) (a : Fin R) :
    (X : ℤ[X])^(a.val+1)-1 ∣ binary s -
      ∑ b : Fin R, (score s (a,b)).val • (X:ℤ[X]) ^ b.val := by
  have eq : (∑ b : Fin R, (score s (a,b)).val • (X:ℤ[X]) ^ b.val) =
      ∑ i ∈ s, (X:ℤ[X]) ^ (i.val % (a.val+1)) := by
    change _ = ∑ i ∈ s, (X:ℤ[X]) ^ (residue a i).val
    rw [← sum_fiberwise s (residue a)]
    apply sum_congr rfl
    intro b _
    change ((s.filter fun i => residue a i = b).card • _) = _
    rw [← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [eq,binary,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have d : (X:ℤ[X])^(a.val+1)-1 ∣ ((X:ℤ[X])^(a.val+1))^(i.val/(a.val+1))-1 :=
    by simpa only [one_pow] using sub_dvd_pow_sub_pow ((X:ℤ[X])^(a.val+1)) 1 (i.val/(a.val+1))
  have m := dvd_mul_of_dvd_left d ((X:ℤ[X])^(i.val%(a.val+1)))
  rw [sub_mul,one_mul,← pow_mul,← pow_add,Nat.div_add_mod] at m
  exact m

theorem fewer_scores (large : 100 ≤ R) : (R^4+1)^(R*R) < 2^(R^4) := by
  have pos : 0 < R := by omega
  have lo : R^4+1 ≤ (2^R)^4 := by
    have l : R+1 ≤ 2^R := Nat.lt_two_pow_self
    apply le_trans _ (Nat.pow_le_pow_left l 4)
    linarith [Nat.zero_le (R^3),Nat.zero_le (R^2),Nat.zero_le R]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left lo _)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  convert Nat.mul_lt_mul_of_pos_right (show 4 < R by omega) (show 0 < R^3 by positivity)
    using 1 <;> ring

theorem collision (large : 100 ≤ R) : ∃ s t : Finset (Fin (R^4)), s ≠ t ∧
    ∀ a : ℕ, 1 ≤ a → a ≤ R → (X : ℤ[X]) ^ a - 1 ∣ binary s - binary t := by
  have count : Fintype.card (Fin R × Fin R → Fin (R^4+1)) <
      Fintype.card (Finset (Fin (R^4))) := by
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_finset]
    simp only [Fintype.card_fin]
    exact fewer_scores large
  obtain ⟨s,t,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt score count
  refine ⟨s,t,ne,?_⟩
  intro a ha hi
  let b : Fin R := ⟨a-1,by omega⟩
  have first := binary_remainder s b
  rw [eq] at first
  have d := dvd_sub first (binary_remainder t b)
  rw [sub_sub_sub_cancel_right,show b.val + 1 = a from Nat.sub_add_cancel ha] at d
  exact d

end Cyclo

open Cyclo

theorem short_multiple {R : ℕ} (large : 100 ≤ R) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree < R^4 ∧ (∀ j : ℕ, |f.coeff j| ≤ 1) ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ R → X^a-1 ∣ f := by
  obtain ⟨s,t,ne,div⟩ := collision large
  let g := binary s - binary t
  have nz : g ≠ 0 := sub_ne_zero.mpr (binary_injective.ne ne)
  have hd : 0 < R^4 := by
    have : 0 < R := by omega
    positivity
  have len : g.natDegree < R^4 := lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt (binary_degree s hd) (binary_degree t hd))
  have limit : ∀ j : ℕ, |g.coeff j| ≤ 1 := difference_coeff s t hd
  have hi := limit g.natDegree
  rw [coeff_natDegree, abs_le] at hi
  rcases (show g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 by
    have := leadingCoeff_ne_zero.mpr nz
    omega) with e | e
  · exact ⟨g,Monic.def.mpr e,len,limit,div⟩
  · refine ⟨-g,by rw [Monic.def,leadingCoeff_neg,e,neg_neg],by rwa [natDegree_neg],?_,?_⟩
    · intro j
      rw [coeff_neg,abs_neg]
      exact limit j
    · intro a pa hi
      exact dvd_neg.mpr (div a pa hi)

end BabaiDiameter.LogLog
