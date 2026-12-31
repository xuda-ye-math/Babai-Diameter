import BabaiDiameter.LogLog.DepthFinish

/-! Product weights count records with a bounded number of coordinates
outside prescribed subgroups. A missed coordinate costs the full logarithmic order. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Records
open Finset

variable {L : Type} [Group L] [Fintype L]

noncomputable def weight (C : ℝ) (K : Subgroup L) (x : L) : ℝ :=
  exp ((if x ∉ K then 1 else 0) * (-C))

theorem one_sum {C : ℝ} (K : Subgroup L) (le : log (Nat.card L) ≤ C) :
    ∑ x, weight C K x ≤ exp (1 + log (Nat.card K)) := by
  have bound (x : L) : weight C K x ≤ (if x ∈ K then 1 else 0) + exp (-C) := by
    by_cases h : x ∈ K
    · simp [weight,h,(exp_pos (-C)).le]
    · simp [weight,h]
  have small : (Nat.card L:ℝ) * exp (-C) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos C)]
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mp le
  have same : (univ.filter (fun x => x ∈ K)).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
  apply (sum_le_sum (s:=univ) (fun x _ => bound x)).trans
  rw [sum_add_distrib,sum_boole,same,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,exp_add,exp_log (Nat.cast_pos.mpr Nat.card_pos)]
  have k : 1 ≤ (Nat.card K:ℝ) := Nat.one_le_cast.mpr Nat.card_pos
  linarith only [k,small,mul_le_mul_of_nonneg_right (add_one_le_exp (1:ℝ))
    (Nat.cast_nonneg (α:=ℝ) (Nat.card K))]

variable {κ : Type} [Fintype κ] {H : κ → Type} [∀ j, Group (H j)] [∀ j, Fintype (H j)]

theorem count (K : ∀ j, Subgroup (H j)) (A : Finset (∀ j, H j)) (ne : A.Nonempty)
    {C δ : ℝ} (cp : 0 ≤ C) (le : ∀ j, log (Nat.card (H j)) ≤ C)
    (cover : ∀ x ∈ A, ((univ.filter (fun j => x j ∉ K j)).card:ℝ) ≤ δ) :
    log (A.card:ℝ) ≤ (Fintype.card κ:ℝ) + (∑ j, log (Nat.card (K j))) + δ*C := by
  let f (j : κ) (x : H j) := weight C (K j) x
  have lower (x) (hx : x ∈ A) : exp (-(δ*C)) ≤ ∏ j, f j (x j) := by
    unfold f weight
    rw [← exp_sum,← sum_mul,sum_boole,mul_neg,exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (cover x hx) cp
  have point (x : ∀ j, H j) : 0 ≤ ∏ j, f j (x j) :=
    prod_nonneg (fun _ _ => (exp_pos _).le)
  have bound : (A.card:ℝ) * exp (-(δ*C)) ≤ exp (∑ j, (1 + log (Nat.card (K j)))) := by
    have h := sum_le_sum (s:=A) lower
    rw [sum_const,nsmul_eq_mul] at h
    apply (h.trans (sum_le_univ_sum_of_nonneg point)).trans
    rw [← Fintype.prod_sum f,exp_sum]
    apply prod_le_prod₀
    · exact fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
    · exact fun j _ => one_sum _ (le j)
  have pos : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  have h := log_le_log (mul_pos pos (exp_pos _)) bound
  rw [log_mul pos.ne' (exp_pos _).ne',log_exp,log_exp,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  linarith only [h]

end Records
end BabaiDiameter.LogLog.Packing
