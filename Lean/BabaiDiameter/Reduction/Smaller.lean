import BabaiDiameter.Reduction.Minimal

set_option autoImplicit false

namespace BabaiDiameter
open Real
universe u

/-- The numerical saving in the smaller-group estimate. -/
theorem cost_drop {u X B h b a : ℝ} (hu : 0 < u) (hx : 1 < log X)
    (hB : 0 < B) (hh : 0 < h) (hb : 0 < b) (ha : 0 < a)
    (shrink : b ≤ (1 - 1 / 2^100) * B) (density : h / (log X ^ 6 * B) ≤ a / b) :
    baseCost u b + slope u X * log (b / a) + 3000*u ≤
      baseCost u B + slope u X * log (B / h) := by
  have xp : 0 < log X := by linarith
  have first : log b ≤ log B - 1 / 2^100 := by
    have lg := log_le_sub_one_of_pos (div_pos hb hB)
    rw [log_div hb.ne' hB.ne'] at lg
    linarith [(div_le_iff₀ hB).mpr shrink]
  have second : log (b / a) ≤ 6 * log (log X) + log (B / h) := by
    have ratio : b / a ≤ log X ^ 6 * (B / h) := by
      rw [← mul_div_assoc, div_le_div_iff₀ ha hh, mul_comm b h]
      rw [mul_comm _ a]
      exact (div_le_div_iff₀ (by positivity) hb).mp density
    have p := log_le_log (div_pos hb ha) ratio
    rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at p
    exact p
  have pp := log_pos hx
  have z := mul_le_mul_of_nonneg_left second (by unfold slope; positivity : 0 ≤ slope u X)
  rw [mul_add, mul_left_comm _ (6:ℝ), slope, div_mul_cancel₀ _ pp.ne'] at z
  have saving := mul_le_mul_of_nonneg_left first hu.le
  unfold baseCost slope
  linarith only [saving, z, hu]

end BabaiDiameter

namespace BabaiDiameter
open Real
universe u

/-- The floor in D costs at most a factor two, since the target is already at least one. -/
theorem rounded_saving {D f g X u : ℝ} (hd : 1 ≤ D) (hx : 1 < log X) (hu : log X ≤ u)
    (bound : D ≤ 64 * X * exp g) (drop : g + 3000*u ≤ f) :
    D ≤ (⌊exp f⌋₊ : ℝ) * exp (-(2000*u)) := by
  have xp : 0 < X := by
    by_contra! h
    exact (by nlinarith : 0 < 64 * X * exp g).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le)
  have dp : 0 < D := by linarith
  have hp : 0 < 64 * X := by positivity
  have lg := log_le_log dp bound
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp, log_mul (by norm_num) xp.ne'] at lg
  have two : 2 * (D * exp (2000*u)) ≤ exp f := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity),
      log_mul dp.ne' (exp_pos _).ne', log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  have one := one_le_mul_of_one_le_of_one_le hd (one_le_exp (by linarith : 0 ≤ 2000*u))
  linarith [Nat.lt_floor_add_one (exp f)]

end BabaiDiameter

namespace BabaiDiameter
open Real
universe u

/-- A diameter estimate for every smaller simple group passing the two tests of Lemma 7.3. -/
theorem smaller_diameter {G T : Type u} [Group G] [Fintype G] [IsSimpleGroup G]
    [Group T] [Fintype T] [IsSimpleGroup T] {u X : ℝ} (hx : 1 < log X) (hu : log X ≤ u)
    (xp : 1 ≤ X) (size : log (Nat.card G) ≤ X) (least : MinimalOrder.{u} u X (Nat.card G))
    {S : Finset G} (hs : Admissible S) (na : ¬ IsMulCommutative T)
    {A : Finset T} (ha : Admissible A)
    (shrink : log (Nat.card T) ≤ (1 - 1 / 2^100) * log (Nat.card G))
    (density : log (S.card : ℝ) / (log X ^ 6 * log (Nat.card G)) ≤
      log (A.card : ℝ) / log (Nat.card T)) :
    ((SimpleGraph.mulCayley (A : Set T)).diam : ℝ) ≤
      (⌊exp (cost u X S)⌋₊ : ℝ) * exp (-(2000*u)) := by
  have gp : 0 < log (Nat.card G : ℝ) := log_pos (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card)
  have tp : 0 < log (Nat.card T : ℝ) := log_pos (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card)
  have small : log (Nat.card T) < log (Nat.card G) := by linarith
  have card : Nat.card T < Nat.card G := by
    by_contra! h
    exact small.not_ge (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr h))
  apply rounded_saving (Nat.one_le_cast.mpr (Vtlean.FiniteSimple.diam_pos ha.generates)) hx hu
    (g := cost u X A)
  · exact (comparison ha.generates xp (small.le.trans size)).2.2.trans
      (mul_le_mul_of_nonneg_left (least T na card A ha) (by positivity))
  exact cost_drop (by linarith) hx gp hs.positive tp ha.positive shrink density

end BabaiDiameter
