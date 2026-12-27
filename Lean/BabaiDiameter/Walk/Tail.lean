import BabaiDiameter.Walk.Costs

/-! Tail bounds for endpoint laws on word balls. These bounds use the
endpoint alone, and so persist under any dominated change of measure. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {A : Finset G} {k X a b t : ℝ}

omit [Fintype G] in
theorem steps_ex_zero (ne : A.Nonempty) (i : ℕ) (φ : G → ℝ) (h : ∀ g ∈ ball A i, φ g = 0) : 
    (steps (unifOn A ne) i).ex φ = 0 := by
  let σ := unifOn A ne
  change (steps σ i).ex φ = 0
  induction i generalizing φ with
  | zero => exact h 1 (one_ball _ _)
  | succ i ih =>
    rw [steps,ex_convolve,← σ.ex_const 0]
    apply σ.ex_congr_support
    intro x hx
    apply ih
    intro y hy
    apply h
    rw [Nat.cast_succ,add_comm]
    exact mem_ball_mul zero_le_one (Nat.cast_nonneg _)
      (subset_ball le_rfl (by simpa [σ] using hx)) hy

theorem geometric_tail (ha : 1 < a) (ne : A.Nonempty) (t : ℝ) :
    (geometric (unifOn A ne) ha).pr (fun g => g ∉ ball A t) ≤ exp (-t/a) := by
  classical
  let n := ⌊t⌋₊
  let μ := geometric (unifOn A ne) ha
  have ap : 0 < a := by linarith
  have bd : μ.pr (fun g => g ∉ ball A t) ≤ survival a^(n+1) := by
    let σ := unifOn A ne
    let f := fun g => if g ∉ ball A t then (1:ℝ) else 0
    have vanish (j : ℕ) (hj : j ≤ n) : (steps σ j).ex f = 0 := by
      apply steps_ex_zero ne j
      intro g hg
      have mem : g ∈ ball A t := by
        unfold ball at hg ⊢
        rw [Nat.floor_natCast] at hg
        exact Finset.pow_subset_pow_right (one_alphabet _) hj hg
      simp [f,mem]
    have series := (hasSum_nat_add_iff' (n+1)).mpr (ex_geometric σ ha f)
    have zero : ∑ i ∈ Finset.range (n+1), lengthWeight a i * (steps σ i).ex f = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [vanish i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_zero]
    rw [zero,sub_zero] at series
    rw [Law.pr_eq]
    exact hasSum_le (fun i => mul_le_of_le_one_right (lengthWeight_nonneg ha _)
      (Law.ex_le_const _ fun x => by unfold f; split <;> norm_num)) series (lengthWeight_tail ha (n+1))
  apply (bd.trans (lengthWeight_exp ha _)).trans
  rw [exp_le_exp,Nat.cast_succ]
  exact div_le_div_of_nonneg_right (neg_le_neg (Nat.lt_floor_add_one _).le) ap.le

theorem Dominated.event {α : Type*} [Fintype α] {μ ν : Law α} {C : ℝ}
    (h : Dominated μ ν C) (p : α → Prop) : μ.pr p ≤ C * ν.pr p := by
  classical
  rw [Law.pr_eq,Law.pr_eq]
  exact h.ex fun _ => by split <;> norm_num

theorem reference_tail (reg : Regime k X) (adm : Admissible A) {μ : Law G}
    (dom : Dominated μ (referenceLaw reg adm) (exp b)) :
    μ.pr (fun g => g ∉ ball A (walkScale k X * t)) ≤ exp (b - t/2) := by
  have ap : 0 < walkScale k X := zero_lt_one.trans reg.walkScale_large
  apply (dom.event _).trans
  apply (mul_le_mul_of_nonneg_left (geometric_tail reg.twice_walkScale _ _) (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by field_simp; ring))

end BabaiDiameter
