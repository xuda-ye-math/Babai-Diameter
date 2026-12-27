import BabaiDiameter.Balance.Rotate

/-! A single replacement suffices for an energy decrement. -/
set_option autoImplicit false
namespace BabaiDiameter.Balance
open Matrix HS Finset
variable {I α : Type*} [Fintype I] {n : ℕ} {s : ℝ} {H : Matrix I I ℂ}

omit [Fintype I] in
theorem update_sum (v : α → Matrix I I ℂ) (f : Fin n → α) (i : Fin n) (a : α) :
    (∑ j, v (Function.update f i a j)) =
      (∑ j, v (f j)) + (v a - v (f i)) := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => v (f j)) (mem_univ i),
    Function.update_self]
  have he : (∑ j ∈ univ.erase i, v (Function.update f i a j)) =
      ∑ j ∈ univ.erase i, v (f j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  abel

theorem sum_bound (A : Fin n → Matrix I I ℂ) (bound : ∀ i, (A i).frobeniusNorm ≤ 2*s) :
    (∑ i, A i).frobeniusNorm ≤ 2*n*s := by
  apply (frobeniusNorm_sum_le _ _).trans
  refine (sum_le_sum (fun i _ => bound i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable [DecidableEq I]
theorem deficit (large : (10:ℝ)^104 ≤ n) (sp : 0 ≤ s)
    (hu : H ∈ unitaryGroup I ℂ) (A : Fin n → Matrix I I ℂ)
    (bad : n*s/10^50 < (H*(∑ i, A i)-(∑ i, A i)*H).frobeniusNorm) :
    ∃ i, 2*dot (∑ j, A j) (rot H (A i) - A i) < -17*s^2 := by
  have step : - (H*(∑ i, A i)-(∑ i, A i)*H).frobeniusNorm^2 < n*(-17*s^2) := by
    have a := pow_lt_pow_left₀ bad (by positivity) (show (2:ℕ) ≠ 0 by decide)
    have b := mul_le_mul_of_nonneg_right large (show 0 ≤ (n:ℝ)*s^2 by positivity)
    linarith only [a,b,show 0 ≤ (n:ℝ)*s^2 by positivity]
  rw [← energy hu] at step
  have e : n*(-17*s^2) = ∑ _ : Fin n, -17*s^2 := by simp
  rw [e] at step
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt step
  exact ⟨i,hi⟩

theorem descend (large : (10:ℝ)^104 ≤ n) (sp : 0 ≤ s)
    (hu : H ∈ unitaryGroup I ℂ) (v : α → Matrix I I ℂ) (f : Fin n → α)
    (bound : ∀ i, (v (f i)).frobeniusNorm ≤ 2*s)
    (bad : n*s/10^50 < (H*(∑ i, v (f i))-(∑ i, v (f i))*H).frobeniusNorm) :
    ∃ i, ∀ a, v a = rot H (v (f i)) →
      (∑ j, v (Function.update f i a j)).frobeniusNorm^2 + s^2 <
      (∑ j, v (f j)).frobeniusNorm^2 := by
  obtain ⟨i,hi⟩ := deficit large sp hu (fun j => v (f j)) bad
  refine ⟨i,fun a he => ?_⟩
  rw [update_sum,he,HS.add_sq]
  have le := frobeniusNorm_sub_le (rot H (v (f i))) (v (f i))
  rw [rotated hu] at le
  have bd := pow_le_pow_left₀ (frobeniusNorm_nonneg _)
    (le.trans (show (v (f i)).frobeniusNorm + (v (f i)).frobeniusNorm ≤ 4*s by
      linarith only [bound i])) 2
  linarith only [hi,bd]

end BabaiDiameter.Balance
