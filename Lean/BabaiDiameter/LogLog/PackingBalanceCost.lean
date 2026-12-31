import BabaiDiameter.LogLog.PackingPrediction

/-! Coercivity of the finite-dimensional potential for diagonal balancing. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I : Type} [Fintype I] (p : Law I) (Q : I → I → ℝ)

def term (t : I → ℝ) (i j : I) := p.mass i * p.mass j * Q i j * exp (t i + t j)

def cost (t : I → ℝ) :=
  (∑ i, ∑ j, term p Q t i j) - ∑ i, 2 * p.mass i * t i

private theorem diagonal {a : ℝ} (ap : 0 ≤ a) (u : ℝ) :
    2*a*|u| ≤ a*a*1*exp (u+u) - 2*a*u + 4 := by
  rw [exp_add]
  by_cases h : 0 ≤ u
  · rw [abs_of_nonneg h]
    have h' : u ≤ exp u := le_trans (by linarith) (add_one_le_exp u)
    have aux := mul_le_mul_of_nonneg_left (mul_self_le_mul_self h h') (mul_nonneg ap ap)
    linarith only [aux,sq_nonneg (a*u-2)]
  · rw [abs_of_nonpos (not_le.mp h).le]
    linarith only [mul_nonneg (mul_nonneg ap ap) (mul_self_nonneg (exp u))]

theorem level (nn : ∀ i j, 0 ≤ Q i j) (diag : ∀ i, Q i i = 1) (t : I → ℝ) (i : I) :
    2 * p.mass i * |t i| ≤ cost p Q t + 4 * Fintype.card I := by
  have nn' (x y : I) : 0 ≤ term p Q t x y :=
    mul_nonneg (mul_nonneg (mul_nonneg (p.mass_nonneg x) (p.mass_nonneg y))
      (nn x y)) (exp_pos _).le
  calc
    _ ≤ ∑ x, 2 * p.mass x * |t x| := single_le_sum
      (f := fun x => 2 * p.mass x * |t x|)
      (fun x _ => mul_nonneg (mul_nonneg (by norm_num) (p.mass_nonneg x)) (abs_nonneg _))
      (mem_univ i)
    _ ≤ ∑ x, ((∑ y, term p Q t x y) - 2 * p.mass x * t x + 4) := by
      apply sum_le_sum
      intro x _
      have le : term p Q t x x ≤ ∑ y, term p Q t x y :=
        single_le_sum (f := term p Q t x) (fun y _ => nn' x y) (mem_univ x)
      refine le_trans ?_ (add_le_add (sub_le_sub le le_rfl) le_rfl)
      unfold term
      rw [diag]
      exact diagonal (p.mass_nonneg x) _
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (4:ℝ)]
      rfl

theorem minimum (pp : ∀ i, 0 < p.mass i) (nn : ∀ i j, 0 ≤ Q i j)
    (diag : ∀ i, Q i i = 1) : ∃ t : I → ℝ, ∀ u, cost p Q t ≤ cost p Q u := by
  let m (i : I) := (cost p Q 0 + 4 * Fintype.card I) / (2 * p.mass i)
  have bounded (t : I → ℝ) (h : cost p Q t ≤ cost p Q 0) : t ∈ Set.Icc (-m) m := by
    have e (i : I) : |t i| ≤ m i := by
      apply (le_div_iff₀ (mul_pos two_pos (pp i))).mpr
      rw [mul_comm]
      exact (level p Q nn diag t i).trans (add_le_add h le_rfl)
    exact ⟨fun i => (abs_le.mp (e i)).1,fun i => (abs_le.mp (e i)).2⟩
  have cont : Continuous (cost p Q) := by unfold cost term; fun_prop
  obtain ⟨t,_,best⟩ := isCompact_Icc.exists_isMinOn
    ⟨0,bounded 0 le_rfl⟩ cont.continuousOn
  refine ⟨t,fun u => ?_⟩
  by_cases h : cost p Q u ≤ cost p Q 0
  · exact best (bounded u h)
  · exact (best (bounded 0 le_rfl)).trans (not_le.mp h).le

end BabaiDiameter.LogLog.Packing.Balance
