import BabaiDiameter.Density.Entropy

/-! Weights for coordinates over a finite alphabet. -/
set_option autoImplicit false
namespace BabaiDiameter.Density
open Real Finset
variable {I K : Type*} [Fintype I] [Fintype K] [Zero K] [DecidableEq K]

noncomputable def weight (x : K) : ℝ :=
  if x = 0 then 1 else 1/(Fintype.card K:ℝ)^32

theorem weight_pos (x : K) : 0 < weight x := by
  have p := Fintype.card_pos (α:=K)
  unfold weight
  split <;> positivity

theorem log_weight (x : K) :
    log (weight x) = (-32 * log (Fintype.card K)) * (if x ≠ 0 then 1 else 0) := by
  by_cases z : x = 0
  · simp [weight,z]
  · rw [weight,ite_eq_right z,ite_eq_left z,one_div,log_inv,log_pow,Nat.cast_ofNat]
    ring

theorem sum_weight [Nontrivial K] :
    (∑ x : K, weight x) ≤ 1 + 1/10^8 := by
  let q := (Fintype.card K:ℝ)
  have h : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have qp : 0 < q := by linarith
  have next (x : K) : weight x ≤ (if x = 0 then 1 else 0) + 1/q^32 := by
    unfold weight
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add]
  apply (sum_le_sum (s:=univ) (fun x _ => next x)).trans
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,card_univ,nsmul_eq_mul]
  apply add_le_add_right
  change q * (1/q^32) ≤ _
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
    pow_succ' q 31]
  exact mul_le_mul_of_nonneg_left
    ((by norm_num : (10:ℝ)^8 ≤ 2^31).trans (pow_le_pow_left₀ (by norm_num) h _)) qp.le

noncomputable def cost (f : I → K) := ∏ i, weight (f i)

theorem cost_pos (f : I → K) : 0 < cost f :=
  prod_pos fun _ _ => weight_pos _

theorem cost_total [DecidableEq I] [Nontrivial K] :
    log (∑ f : I → K, cost f) ≤ Fintype.card I*(1/10^8:ℝ) := by
  classical
  have zp : 0 < ∑ x : K, weight x := sum_pos (fun _ _ => weight_pos _) univ_nonempty
  have le : log (∑ x : K, weight x) ≤ 1/10^8 := by
    linarith only [log_le_sub_one_of_pos zp,sum_weight (K:=K)]
  unfold cost
  rw [← Fintype.prod_sum (fun (_ : I) (x : K) => weight x),prod_const,card_univ,log_pow]
  exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)

end BabaiDiameter.Density
