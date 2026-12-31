import BabaiDiameter.LogLog.WindowPrefixEstimate
import BabaiDiameter.Energy.Bounds

/-! Passing between capped energies and exceptional events at the zero center. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Prefix
open Real Matrix Vtlean.NonVN

theorem conditional_tail {α : Type} [Fintype α] {μ : Law α} {B E : ℝ} {f : α → ℝ}
    (lo : 0 ≤ B) (pos : 0 < E) (cap : cappedMax μ B f ≤ E) :
    μ.pr (fun g => 2 * E < f g) ≤ exp (-B) := by
  classical
  let bad := fun g => 2 * E < f g
  by_contra! high
  have p : 0 < μ.pr bad := (exp_pos _).trans high
  have dom : Dominated (μ.cond bad) μ (exp B) := by
    intro g
    rw [Law.mass_cond p]
    split
    · rw [div_le_iff₀ p]
      apply le_trans _ (mul_le_mul_of_nonneg_left high.le
        (mul_nonneg (exp_pos _).le (μ.mass_nonneg g)))
      rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    · exact mul_nonneg (exp_pos _).le (μ.mass_nonneg _)
  have le : 2 * E ≤ (μ.cond bad).ex f :=
    Law.const_le_ex_support _ (fun _ hg => le_of_lt ((Law.mem_support_cond p).mp hg).2)
  linarith only [pos, le, (le_cappedMax lo dom f).trans cap]

variable {G : Type} [Group G] [Fintype G] {x : G} {v : G → ℝ} {μ : Law G} {B E b t : ℝ}

theorem old_tail (lo : 0 ≤ B) (pos : 0 < E) (cap : energy v μ x B 0 ≤ E) :
    μ.pr (fun g => √(2 * E) < orb v x g) ≤ exp (-B) := by
  apply le_trans _ (conditional_tail lo pos cap)
  apply μ.pr_mono
  intro g bad
  rw [quadratic, add_zero]
  have sq := (sq_lt_sq₀ (sqrt_nonneg _) (l2Norm_nonneg _)).mpr bad
  rw [sq_sqrt (by positivity)] at sq
  exact sq

theorem new_bound (small : l2Norm v ≤ 2) (lo : 0 ≤ b) :
    energy v μ x b 0 ≤ t ^ 2 + 16 * (exp b * μ.pr (fun g => t < orb v x g)) := by
  apply cappedMax_le lo
  intro ν dom
  let bad := fun g => t < orb v x g
  have inside (g : G) (hg : ¬bad g) : quadratic v x 0 g ≤ t ^ 2 := by
    rw [quadratic, add_zero]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) (not_lt.mp hg) 2
  have all (g : G) : quadratic v x 0 g ≤ 16 := by
    rw [quadratic, add_zero]
    have bound := (displacement_trivial v (g * x * g⁻¹)).trans
      (mul_le_mul_of_nonneg_left small (by norm_num))
    exact (pow_le_pow_left₀ (l2Norm_nonneg _) bound 2).trans (by norm_num)
  exact (ex_exception ν bad (sq_nonneg _) inside all).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (dom.event bad) (by norm_num)))

end BabaiDiameter.LogLog.Window.Prefix
