import BabaiDiameter.Walk.Flow

/-! Mean occupation after tilting. The loss is linear in the logarithm
of the bound on the endpoint density. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset
namespace Tilt
variable {G : Type*} [Group G] [Fintype G] {a B : ℝ} {σ τ : Law G}
  (T : Tilt σ τ a B)

noncomputable def alive (n : ℕ) := survival a ^ n * (steps σ n).ex T.potential
noncomputable def total := ∑ g, T.occupation g

theorem alive_succ (n : ℕ) :
    T.alive n = lengthWeight a n * (steps σ n).ex T.density + T.alive (n+1) := by
  have h := (steps σ n).ex_congr T.potential_eq
  rw [Law.ex_add,Law.ex_const_mul,Law.ex_const_mul] at h
  unfold alive lengthWeight
  rw [h,pow_succ,steps,ex_convolve_right]
  ring

theorem alive_le (n : ℕ) : T.alive n ≤ 1 := by
  induction n with
  | zero => simp only [alive,pow_zero,steps,Law.ex_pure,T.potential_one,mul_one,le_refl]
  | succ n ih =>
    rw [T.alive_succ] at ih
    exact (le_add_of_nonneg_left (mul_nonneg (lengthWeight_nonneg T.scale n)
      ((steps σ n).ex_nonneg _ T.density_nonneg))).trans ih

theorem alive_sum : HasSum T.alive T.total := by
  have ap := T.positive
  have u := (ex_geometric σ T.scale T.potential).mul_left a
  have eq : T.total = a * T.base.ex T.potential := by
    simp only [total,occupation,Law.ex_eq_sum_mass,mul_sum,mul_assoc]
  rw [eq]
  apply u.congr_fun
  intro n
  unfold alive lengthWeight
  field_simp

theorem total_cut (N : ℕ) :
    T.total ≤ N + exp B * (a * survival a ^ N) := by
  have ap := T.positive
  have tail := (hasSum_nat_add_iff' N).mpr T.alive_sum
  have major := ((lengthWeight_tail T.scale N).mul_left a).mul_left (exp B)
  have le : T.total - ∑ i ∈ range N, T.alive i ≤ exp B * (a * survival a ^ N) := by
    refine hasSum_le (fun n => ?_) tail major
    change survival a ^ (n+N) * (steps σ (n+N)).ex T.potential ≤
      exp B * (a * lengthWeight a (n+N))
    apply le_trans (mul_le_mul_of_nonneg_left ((steps σ (n+N)).ex_le_const T.potential_le)
      (pow_nonneg (survival_pos T.scale).le _))
    unfold lengthWeight
    field_simp
    exact le_rfl
  have cut : ∑ i ∈ range N, T.alive i ≤ N := by
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=range N) (fun i _ => T.alive_le i))
  linarith only [le,cut]

theorem total_bound (hB : 0 ≤ B) : T.total ≤ a * (B + 2) := by
  have ap := T.positive
  let N := ⌈a*B⌉₊
  have bound : exp B * survival a ^ N ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (lengthWeight_exp T.scale N) (exp_pos B).le)
    rw [← exp_add,exp_le_one_iff,← le_neg_iff_add_nonpos_left,neg_div,neg_le_neg_iff,le_div_iff₀ ap,
      mul_comm]
    exact Nat.le_ceil _
  have cut : (N:ℝ) < a*B+1 := Nat.ceil_lt_add_one (mul_nonneg ap.le hB)
  linarith only [cut,T.scale,T.total_cut N,mul_le_mul_of_nonneg_left bound ap.le]

end Tilt
end BabaiDiameter
