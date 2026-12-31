import BabaiDiameter.LogLog.BridgeWeight

/-! Deterministic comparison of two equal-size samples of the finite
family. The index sets need not be disjoint. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {I : Type*} [Fintype I] (v : I → E d) {n : ℕ}
  {B C : Finset I}

theorem W_pair_sum (hn : 1 ≤ n) (hB : B.card = n) (C : Finset I) (z : E d) :
    (∑ a ∈ B ×ˢ C, exp (direction (v a.1-v a.2) z ^ 2/4 - W v n z)) ≤ (n:ℝ)^2 := by
  have hn' : n ≤ Fintype.card I := hB ▸ B.card_le_univ
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp_rw [exp_sub]
  rw [← Finset.sum_div,div_le_iff₀ (exp_pos _),W_exp v hn hn',pairWeight,
    mul_div_cancel₀ _ (sq_pos_of_pos p).ne',Finset.sum_product]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun _ _ _ => Finset.sum_nonneg (fun _ _ => exp_nonneg _)))
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
    (fun _ _ _ => exp_nonneg _)

theorem W_pair_square (hn : 1 ≤ n) (hB : B.card = n) (hC : C.card = n) (z : E d) :
    (∑ a ∈ B ×ˢ C, direction (v a.1-v a.2) z ^ 2) ≤ 4 * (n:ℝ)^2 * W v n z := by
  have e := W_pair_sum v hn hB C z
  have b := (Finset.sum_le_sum (s:=B ×ˢ C) fun a _ =>
    add_one_le_exp (direction (v a.1-v a.2) z ^ 2/4 - W v n z)).trans e
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    Finset.sum_const,Finset.sum_const,Finset.card_product,hB,hC,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_mul] at b
  linarith only [b]

theorem W_pair_inner (hn : 1 ≤ n) (hB : B.card = n) (hC : C.card = n) (z : E d)
    {u : ℝ} (dist : ∀ i ∈ B, ∀ j ∈ C, ‖v i-v j‖ ≤ u) :
    (∑ a ∈ B ×ˢ C, ⟪z,v a.1-v a.2⟫)^2 ≤
      (4 * (n:ℝ)^2 * W v n z) * ((n:ℝ)^2 * u^2) := by
  have i := W_pair_square v hn hB hC z
  have j : (∑ a ∈ B ×ˢ C, ‖v a.1-v a.2‖^2) ≤ (n:ℝ)^2 * u^2 := by
    have a := Finset.sum_le_card_nsmul (B ×ˢ C) (fun a => ‖v a.1-v a.2‖^2) (u^2)
      (fun a ha => pow_le_pow_left₀ (norm_nonneg _)
        (dist _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp ha).2) _)
    simpa only [Finset.card_product,hB,hC,nsmul_eq_mul,Nat.cast_mul,sq] using a
  have b := Finset.sum_mul_sq_le_sq_mul_sq (B ×ˢ C)
    (fun a => direction (v a.1-v a.2) z) (fun a => ‖v a.1-v a.2‖)
  simp only [direction_norm] at b
  exact b.trans (mul_le_mul i j (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    ((Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans i))

def sampleMean (B : Finset I) := (B.card:ℝ)⁻¹ • ∑ i ∈ B, v i

omit [Fintype I] in
theorem sampleMean_inner (hn : 1 ≤ n) (hB : B.card = n) (hC : C.card = n) (z : E d) :
    (n:ℝ)^2 * ⟪z,sampleMean v B-sampleMean v C⟫ =
      ∑ a ∈ B ×ˢ C, ⟪z,v a.1-v a.2⟫ := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [sampleMean,hB,hC,inner_sub_right,real_inner_smul_right,inner_sum,
    Finset.sum_product,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  field_simp

theorem W_average (hn : 1 ≤ n) (hB : B.card = n) (hC : C.card = n)
    {u : ℝ} (dist : ∀ i ∈ B, ∀ j ∈ C, ‖v i-v j‖ ≤ u) (z : E d) :
    |⟪z,sampleMean v B-sampleMean v C⟫| ≤ 2 * √(W v n z) * u := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < B.card by rw [hB]; exact hn)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < C.card by rw [hC]; exact hn)
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have q : 0 ≤ u := (norm_nonneg _).trans (dist i hi j hj)
  have r := W_nonneg v hn (show n ≤ Fintype.card I from hB ▸ B.card_le_univ) z
  have b := W_pair_inner v hn hB hC z dist
  rw [← sampleMean_inner v hn hB hC] at b
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt r]
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ)^4 by positivity)).mp
  linarith only [b]

end BabaiDiameter.LogLog.Bridge
