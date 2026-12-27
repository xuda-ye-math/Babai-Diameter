import BabaiDiameter.Recording.Code

/-! The observation count pays for the input entropy away from the marked coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.Recording
open Finset Vtlean.NonVN Real
variable {A E B : Type*} [Fintype A] [Fintype E] [Fintype B] [Nonempty A]

variable [DecidableEq E] [Nonempty B]

theorem entropy (f : (E → A) → B) (m : (E → A) → E → Prop)
    (recover : ∀ x y, f x = f y → ∀ i, ¬ m x i → ¬ m y i → x i = y i) :
    (Fintype.card E:ℝ) * log (Fintype.card A) ≤ log (Fintype.card B) + Fintype.card E +
      (unif (E → A)).ex (count m) * log (Fintype.card A) := by
  classical
  have flat (x : E → A) :
      (unif (E → A)).mass x ≤ exp (-log (Fintype.card (E → A))) := by
    rw [mass_unif,exp_neg,exp_log (by positivity),one_div]
  have ent := Density.entropy (unif (E → A)) (fun x => cost (code f m x))
    (fun _ => cost_pos _) flat
  have le : (∑ x, cost (code f m x)) ≤ ∑ w : B × (E → Option A), cost w :=
    sum_le_sum_of_injOn (code f m) (injective f m recover).injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun a _ _ => (cost_pos a).le)
  rw [total] at le
  have h := ent.trans (log_le_log (sum_pos (fun _ _ => cost_pos _) univ_nonempty) le)
  simp only [Fintype.card_fun,Nat.cast_pow,log_pow,log_cost,Law.ex_mul_const] at h
  rw [log_mul (by positivity) (by positivity),log_pow] at h
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (Fintype.card E))]


end BabaiDiameter.Recording
