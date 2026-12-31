import BabaiDiameter.LogLog.QuantumBlocksGrid

/-! Averaging the grid over its translations. The bound only uses a
single quadratic commutator estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

variable {n : ℕ} {x y v w : ℝ}

theorem translation_cost (mp : 0 < m) (np : 0 < (n:ℝ))
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (dist : |x-y| ≤ v) (wp : 0 ≤ w) :
    (∑ r : Fin n, if tick m r x = tick m r y then 0 else w) ≤
      w+n*(n*m)^2*(v^2*w) := by
  by_cases near : m*|x-y| < 1/(n:ℝ)
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    by_cases e : ∃ r : Fin n, tick m r x ≠ tick m r y
    · obtain ⟨r,dr⟩ := e
      rw [sum_eq_single_of_mem r (mem_univ _),ite_eq_right dr]
      intro s _ sr
      apply ite_eq_left
      by_contra ds
      rcases lt_or_gt_of_ne sr with h | h
      · exact one_edge mp hx hy near h ds dr
      exact one_edge mp hx hy near h dr ds
    push Not at e
    simp only [e,ite_true,sum_const_zero]
    exact wp
  have h : 1 ≤ n*m*v := by
    have t := (div_le_iff₀ np).mp (le_of_not_gt near)
    have u := mul_le_mul_of_nonneg_left dist (by positivity : 0 ≤ (n:ℝ)*m)
    linarith only [t,u]
  have hs := one_le_pow₀ (n:=2) h
  rw [mul_pow] at hs
  calc
    _ ≤ ∑ _r : Fin n, w := by
      refine sum_le_sum fun r _ => ?_
      split
      · exact wp
      exact le_rfl
    _ = n*w := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ n*(n*m)^2*(v^2*w) := by
      linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)*w)]
    _ ≤ _ := le_add_of_nonneg_left wp

theorem ceil_above {x : ℝ} (p : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  apply (Nat.ceil_lt_add_one (zero_le_one.trans p)).le.trans
  linarith only [p]

theorem translation_parameters (big : 10^10 ≤ m) :
    ∃ n : ℕ, 0 < n ∧ 1/(n:ℝ) + (n*m)^2*(1/m^300)^2 ≤ 1/m^90 := by
  have mp : 1 ≤ m := by linarith only [big]
  have p := zero_lt_one.trans_le mp
  let n := ⌈m^100⌉₊
  have low : m^100 ≤ (n:ℝ) := Nat.le_ceil _
  have high : (n:ℝ) ≤ 2*m^100 := ceil_above (one_le_pow₀ mp)
  have np := lt_of_lt_of_le (by positivity : 0 < m^100) low
  refine ⟨n,Nat.cast_pos.mp np,?_⟩
  have t : (n*m)^2*(1/m^300)^2 ≤ 4/m^100 := by
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right high p.le) 2)
      (by positivity : 0 ≤ (1/m^300)^2)).trans
    calc
      _ = 4/m^398 := by field_simp; ring
      _ ≤ 4/m^100 := div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (pow_le_pow_right₀ mp (by decide))
  apply (add_le_add (one_div_le_one_div_of_le (by positivity) low) t).trans
  field_simp
  have h : m^1 ≤ m^10 := pow_le_pow_right₀ mp (by decide)
  rw [pow_one] at h
  linarith only [h,big]

variable [Fintype I]

theorem grid_shift (big : 10^10 ≤ m) (R : Matrix I I ℂ)
    (unit : R.frobeniusNorm^2 = 1) (z : I → ℂ)
    (cost : (∑ i, ∑ j, ‖z i-z j‖^2*‖R i j‖^2) ≤ (1/m^300)^2)
    (f : I → ℝ) (bd : ∀ i, |f i| ≤ 1) (dist : ∀ i j, |f i-f j| ≤ ‖z i-z j‖) :
    ∃ (n : ℕ) (r : Fin n), off R (fun i => tick m r (f i)) ≤ 1/m^90 := by
  have mp : 0 < m := by linarith only [big]
  obtain ⟨n,np,room⟩ := translation_parameters big
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have h (i j : I) := translation_cost mp p (bd i) (bd j) (dist i j) (sq_nonneg ‖R i j‖)
  let g (r : Fin n) := off R (fun i => tick m r (f i))
  have high : (∑ r, g r) ≤ 1+n*(n*m)^2*((1/m^300)^2) := by
    apply le_trans _ (add_le_add (le_refl 1)
      (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ (n:ℝ)*(n*m)^2)))
    rw [← unit,frobeniusNorm_sq]
    unfold g off
    rw [sum_comm]
    simp only [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ => le_trans ?_ (h i j)
    refine sum_le_sum fun r _ => ?_
    by_cases he : tick m r (f i) = tick m r (f j) <;> simp [he]
  obtain ⟨r,_,min⟩ := univ.exists_min_image g ⟨⟨0,np⟩,mem_univ _⟩
  refine ⟨n,r,?_⟩
  have q := (sum_le_sum min).trans high
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  have e : g r ≤ 1/(n:ℝ)+(n*m)^2*(1/m^300)^2 := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,mul_one_div,div_self p.ne']
    linarith only [q]
  exact e.trans room

end Cluster
end BabaiDiameter.LogLog.Quantum
