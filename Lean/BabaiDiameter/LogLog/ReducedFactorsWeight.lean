import BabaiDiameter.LogLog.ReducedFactorsBlock
import BabaiDiameter.Expenses.Degree

/-! Weighted logarithmic order estimates for the factors and their replacements. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ReducedFactors
open Real
attribute [local instance] Block.grp Block.fin Block.simple

theorem half {H : ℝ} (h : 0 ≤ H) : 1 / 2 ≤ log (2 + H) :=
  Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) (by linarith))

theorem factorial_cost {n : ℕ} {H : ℝ} (h : 0 ≤ H) (le : (n : ℝ) ≤ 20 * H) :
    log (n.factorial : ℝ) ≤ n * (40 * log (2 + H)) := by
  apply (Expenses.factorial n).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have t := log_le_log (by positivity : 0 < (n : ℝ) + 1)
    (show (n : ℝ) + 1 ≤ 20 * (2 + H) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at t
  linarith [half h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)]

namespace Block
variable {T : Type} [Group T] (b : Block T)

noncomputable def weight : ℝ := b.count * log (Nat.card b.V)

theorem order : log (Nat.card (Fin b.count → b.V)) = b.weight := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]
  rfl

theorem count_le : (b.count : ℝ) ≤ 2 * b.weight := by
  have h : (2 : ℝ) ≤ Nat.card b.V := by
    exact_mod_cast (Finite.one_lt_card (α := b.V) : 2 ≤ Nat.card b.V)
  have t := Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) h)
  unfold weight
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg b.count)]

theorem lower : 1 ≤ 2 * b.weight :=
  (show (1 : ℝ) ≤ b.count by exact_mod_cast (b.pos : 1 ≤ b.count)).trans b.count_le

theorem nonneg : 0 ≤ b.weight := by linarith [b.lower]

theorem degree {n : ℕ} (hn : 5 ≤ n) (e : Nonempty (T ≃* alternatingGroup (Fin n))) :
    (n : ℝ) ≤ 20 * b.weight := by
  have t : (n : ℝ) ≤ 10 * b.count := by exact_mod_cast b.bound n hn e
  linarith [b.count_le]

theorem cost [Finite T] {H : ℝ} (le : b.weight ≤ H) :
    log (Nat.card T) ≤ 20 * b.weight * (40 * log (2 + H)) := by
  have nn := b.nonneg.trans le
  by_cases alt : IsAlternatingCopy T
  · obtain ⟨n, hn, ⟨e⟩⟩ := alt
    have ord := alternating_order hn e
    have deg := b.degree hn ⟨e⟩
    apply (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (show Nat.card T ≤ n.factorial by omega))).trans
    apply (factorial_cost nn (by linarith : (n : ℝ) ≤ 20 * H)).trans
    exact mul_le_mul_of_nonneg_right deg (by linarith [half nn])
  · obtain ⟨one, ⟨e⟩⟩ := b.retain alt
    have eq : log (Nat.card T) = b.weight := by
      rw [weight, one, Nat.cast_one, one_mul, Nat.card_congr e.toEquiv]
    rw [eq]
    linarith [b.nonneg, mul_le_mul_of_nonneg_left (half nn) b.nonneg]

end Block
end BabaiDiameter.LogLog.ReducedFactors
