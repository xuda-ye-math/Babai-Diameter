import BabaiDiameter.Reduction.Critical

/-! Quantitative window parameters for the two applications of the model construction. -/

set_option autoImplicit false

namespace BabaiDiameter
open Real Finset Vtlean.NonVN Matrix
universe u
variable {G : Type u} [Group G] [Fintype G] {k X : ℝ} {S : Finset G} {v : G → ℝ}

noncomputable def radiusScale (k X : ℝ) : ℝ := exp (k * log X)

noncomputable def budgetRadius (k X : ℝ) (A : Finset G) : ℝ :=
  (⌊exp (cost (k * log X) X A)⌋₊ : ℝ)

/-- An upper bound uniform in the admissible alphabet. -/
noncomputable def budgetCap (k X : ℝ) : ℝ := exp (10^41 * (k * log X) * log X)

theorem strong_cost_lower {u X : ℝ} (hu : 0 < u) (hx : 1 < log X)
    (size : 1 ≤ log (Nat.card G : ℝ)) (hs : Admissible S) :
    10^18 * u ≤ cost u X S := by
  have order : log (S.card : ℝ) ≤ log (Nat.card G : ℝ) := by
    apply log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, hs.unit⟩))
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have a : 0 < log (S.card : ℝ) := by
    have : Nontrivial G := by
      rw [← not_subsingleton_iff_nontrivial]
      intro sub
      rw [Nat.card_eq_one_iff_unique.mpr ⟨sub, inferInstance⟩] at size
      norm_num at size
    exact hs.positive
  have nonneg : 0 ≤ log (log (Nat.card G : ℝ) / log (S.card : ℝ)) :=
    log_nonneg ((le_div_iff₀ a).mpr (by rwa [one_mul]))
  have sp : 0 < slope u X := div_pos (by positivity) (log_pos hx)
  have b : 10^18 * u ≤ baseCost u (log (Nat.card G)) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^18 ≤ 10^40) hu.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (log_nonneg size)))
  exact b.trans (le_add_of_nonneg_right (mul_nonneg sp.le nonneg))

namespace Critical

theorem log_large (h : Critical k X S v) : 3 ≤ log X := by
  linarith [h.lower,h.big]

theorem scale_large (h : Critical k X S v) : 1 ≤ k * log X :=
  one_le_mul_of_one_le_of_one_le (by linarith [h.lower]) (by linarith [h.log_large])

theorem scale_pos (h : Critical k X S v) : 0 < k * log X := zero_lt_one.trans_le h.scale_large

theorem radius_exceeds (h : Critical k X S v) : 1 < radiusScale k X :=
  Real.one_lt_exp_iff.mpr h.scale_pos

theorem uniform_cap [Nontrivial G] (h : Critical k X S v)
    (A : Finset G) (ha : Admissible A) :
    exp (cost (k * log X) X A) ≤ budgetCap k X :=
  exp_le_exp.mpr (cost_bound h.scale_pos h.log_large h.size ha)

theorem radius_le_norm (h : Critical k X S v) :
    budgetRadius k X S ≤ l2Norm v := by
  rw [h.norm]
  exact (Nat.floor_le (exp_pos _).le).trans h.long.le

theorem norm_lt_order [Nontrivial G] (h : Critical k X S v) :
    l2Norm v < Nat.card G := by
  have cmp := (comparison h.optimal.1.generates h.xpos h.size).2.1
  have le : 1 ≤ √(2:ℝ) :=
    by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [← h.norm] at cmp
  exact ((le_mul_of_one_le_left (l2Norm_nonneg _) le).trans cmp).trans_lt
    (Nat.cast_lt.mpr (Vtlean.FiniteSimple.diam_lt_order h.optimal.1.generates))

theorem norm_le_exp [Nontrivial G] (h : Critical k X S v) : l2Norm v ≤ exp X :=
  h.norm_lt_order.le.trans ((log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mp h.size)

theorem group_large [Nontrivial G] (h : Critical k X S v) :
    1 ≤ log (Nat.card G : ℝ) := by
  have lower := cost_lower h.scale_pos (by linarith [h.log_large]) h.optimal.1
  have lt := h.norm_lt_order
  rw [h.norm] at lt
  exact (h.scale_large.trans lower).trans ((lt_log_iff_exp_lt
    (Nat.cast_pos.mpr Nat.card_pos)).mpr (h.long.trans lt)).le

theorem window_cost [Nontrivial G] (h : Critical k X S v) :
    10^18 * (k * log X) ≤ cost (k * log X) X S :=
  strong_cost_lower h.scale_pos (by linarith [h.log_large]) h.group_large h.optimal.1

theorem budget_floor [Nontrivial G] (h : Critical k X S v) :
    exp (10^18 * (k * log X)) / 2 ≤ budgetRadius k X S := by
  have b := exp_le_exp.mpr h.window_cost
  have hi := Real.add_one_le_exp ((10:ℝ)^18 * (k * log X))
  unfold budgetRadius
  have ht : 2 ≤ exp ((10:ℝ)^18 * (k * log X)) := by
    apply le_trans _ hi
    have w := mul_le_mul_of_nonneg_left h.scale_large (by positivity : (0:ℝ) ≤ 10^18)
    linarith only [w]
  have step := Nat.lt_floor_add_one (exp (cost (k * log X) X S))
  have floor_half (x y z : ℝ) (least : 2 ≤ x) (le : x ≤ y) (gap : y < z + 1) : x / 2 ≤ z := by
    linarith
  exact floor_half _ _ _ ht b step

theorem radii_fit [Nontrivial G] (h : Critical k X S v) :
    radiusScale k X ^ 40 ≤ budgetRadius k X S * exp (-(1000 * (k * log X))) := by
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  apply le_trans _ h.budget_floor
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  unfold radiusScale
  rw [← exp_nat_mul, ← exp_add, ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_add, exp_le_exp]
  norm_num
  linarith only [log_two_lt_d9, h.scale_large]

theorem budget_le_cap [Nontrivial G] (h : Critical k X S v) :
    budgetRadius k X S ≤ budgetCap k X :=
  (Nat.floor_le (exp_pos _).le).trans (h.uniform_cap _ h.optimal.1)

theorem short_movement [IsSimpleGroup G] (h : Critical k X S v)
    {T : Finset G} (gen : Subgroup.closure (T : Set G) = ⊤) {x : G} (hx : x ≠ 1)
    {z : G → ℝ} (hz : l2Norm z ≤ l2Norm v / 4) (hzero : ∑ t, z t = 0) :
    ∃ g ∈ ball T (⌈2 * X⌉₊ : ℝ), 3 * budgetRadius k X S / (4 * budgetCap k X) ≤
      displacement (v + z) (g * x * g⁻¹) := by
  have zero : ∑ t, (v + z) t = 0 := by
    simp only [Pi.add_apply, sum_add_distrib, h.mean, hzero, add_zero]
  obtain ⟨g, len, moves⟩ := movement h.optimal h.uniform_cap h.size gen hx h.norm hz zero
  refine ⟨g,len,le_trans ?_ moves⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (by norm_num))
    (by unfold budgetCap; positivity)

end Critical
end BabaiDiameter
