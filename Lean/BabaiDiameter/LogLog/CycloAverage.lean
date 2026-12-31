import BabaiDiameter.LogLog.CycloFourier

/-! Average a marked frequency on a short interval. Replacing the polynomial
values by their values at one sample costs at most one eighth of the maximum.
The off-diagonal periods cost at most one further eighth. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset

variable {D i j N b : ℕ} {S : Finset ℂ} {P : ℂ → ℂ[X]} {M δ : ℝ} {z : ℂ}

theorem variation_sum (d : 0 < D) (size : S.card ≤ D) (mp : 0 ≤ M)
    (f : ℂ → ℂ) (point : ∀ w ∈ S, (D:ℝ) * ‖f w‖ ≤ M/8) :
    ‖∑ w ∈ S, f w‖ ≤ M/8 := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr d : (0:ℝ) < D)).mp
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg D)).trans
  rw [mul_sum]
  apply (sum_le_sum point).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

theorem constant_row (d : 0 < D) (size : S.card ≤ D) (mp : 0 ≤ M)
    (roots : ∀ w ∈ S, 1 ≤ orderOf w ∧ orderOf w ≤ 2*D^2) (hz : z ∈ S)
    (data : ‖∑ w ∈ S, w^j * (P w).eval (j:ℂ)‖ ≤ δ)
    (near : ∀ w ∈ S, (D:ℝ)*‖(P w).eval (j:ℂ) - (P w).eval (i:ℂ)‖ ≤ M/8) :
    ‖∑ w ∈ S, (w/z)^j * (P w).eval (i:ℂ)‖ ≤ δ + M/8 := by
  let A w := (w/z)^j * (P w).eval (j:ℂ)
  let B w := (w/z)^j * (P w).eval (i:ℂ)
  have upper : ‖∑ w ∈ S, A w‖ ≤ δ := by
    have e : (∑ w ∈ S, A w) = (∑ w ∈ S, w^j * (P w).eval (j:ℂ)) * (z^j)⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      unfold A
      rw [div_pow,div_eq_mul_inv,mul_right_comm]
    rw [e,norm_mul,norm_inv,norm_pow,root_norm z (roots z hz).1,one_pow,inv_one,mul_one]
    exact data
  have lower : ‖(∑ w ∈ S, A w) - ∑ w ∈ S, B w‖ ≤ M/8 := by
    rw [← sum_sub_distrib]
    apply variation_sum d size mp
    intro w hw
    unfold A B
    rw [← mul_sub,norm_mul,norm_pow,root_ratio_norm (roots z hz).1 (roots w hw).1,
      one_pow,one_mul]
    exact near w hw
  have tr := norm_sub_le (∑ w ∈ S, A w) ((∑ w ∈ S, A w) - ∑ w ∈ S, B w)
  rw [sub_sub_cancel] at tr
  exact tr.trans (add_le_add upper lower)

theorem cross_price (d2 : 2 ≤ D) : (D:ℝ) * (4 * (D:ℝ)^4) ≤ (D:ℝ)^10 / 8 := by
  have h : 32 ≤ (D:ℝ)^5 := by
    have lo : (2:ℝ) ≤ D := by exact_mod_cast d2
    exact le_trans (by norm_num : (32:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) lo _)
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (D:ℝ)^5 by positivity)]

theorem average (d2 : 2 ≤ D) (size : S.card ≤ D) (mp : 0 ≤ M)
    (roots : ∀ w ∈ S, 1 ≤ orderOf w ∧ orderOf w ≤ 2*D^2) (hz : z ∈ S)
    (top : ∀ w ∈ S, ‖(P w).eval (i:ℂ)‖ ≤ M)
    (rows : ∀ j ∈ range (D^10), ‖∑ w ∈ S, (w/z)^(b+j) * (P w).eval (i:ℂ)‖ ≤ δ + M/8) :
    ‖(P z).eval (i:ℂ)‖ ≤ δ + M/4 := by
  classical
  let N := D^10
  let T (j : ℕ) (w : ℂ) := (w/z)^(b+j) * (P w).eval (i:ℂ)
  let A := fun w => ∑ j ∈ range N, T j w
  have a : ‖∑ w ∈ S, A w‖ ≤ N*(δ + M/8) := by
    unfold A
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum rows).trans
    rw [sum_const,card_range,nsmul_eq_mul]
  have c : ‖∑ w ∈ S.erase z, A w‖ ≤ (N:ℝ)*M/8 := by
    apply (norm_sum_le _ _).trans
    have step (w : ℂ) (hw : w ∈ S.erase z) : ‖A w‖ ≤ (4*(D:ℝ)^4)*M := by
      obtain ⟨ne,wS⟩ := mem_erase.mp hw
      unfold A T
      rw [← sum_mul,norm_mul]
      exact mul_le_mul (cross_period (roots z hz) (roots w wS) ne b N) (top w wS)
        (norm_nonneg _) (by positivity)
    apply (sum_le_sum step).trans
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    have count := (Nat.cast_le (α:=ℝ)).mpr (card_erase_le.trans size : (S.erase z).card ≤ D)
    have hi := (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 4*(D:ℝ)^4)).trans
      (cross_price d2)
    unfold N
    rw [Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_right hi mp]
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [root_norm z (roots z hz).1]; norm_num)
  have d : ‖A z‖ = (N:ℝ)*‖(P z).eval (i:ℂ)‖ := by
    simp only [A,T,div_self nz,one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,norm_mul,
      Complex.norm_natCast]
  have tr := norm_sub_le (∑ w ∈ S, A w) (∑ w ∈ S.erase z, A w)
  have e := add_sum_erase S A hz
  rw [← e,add_sub_cancel_right,d] at tr
  rw [← e] at a
  have p : 0 < (N:ℝ) := by
    have : 0 < D := by omega
    unfold N
    positivity
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [a,c,tr]

end BabaiDiameter.LogLog.Cyclo
