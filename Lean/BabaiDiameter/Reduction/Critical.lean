import BabaiDiameter.Reduction.Minimal

set_option autoImplicit false

namespace BabaiDiameter
open Real Matrix
universe u

theorem cost_lower {G : Type u} [Group G] [Fintype G] [Nontrivial G] {S : Finset G}
    {u X : ℝ} (hu : 0 < u) (hx : 1 < log X) (hs : Admissible S) :
    u ≤ cost u X S := by
  have two : (2:ℝ) ≤ (Nat.card G : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (show 2 ≤ Fintype.card G from Fintype.one_lt_card)
  have half := Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) two)
  have first := log_le_log (by norm_num) half
  rw [one_div, log_inv] at first
  have ge : u ≤ baseCost u (log (Nat.card G)) := by
    unfold baseCost
    linarith only [hu, mul_le_mul_of_nonneg_left first hu.le, mul_lt_mul_of_pos_left log_two_lt_d9 hu]
  have order : log (S.card : ℝ) ≤ log (Nat.card G) := by
    apply log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, hs.unit⟩))
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have last : 0 ≤ log (log (Nat.card G : ℝ) / log (S.card : ℝ)) := log_nonneg ((le_div_iff₀ hs.positive).mpr (by rwa [one_mul]))
  have sp : 0 < slope u X := div_pos (by positivity) (log_pos hx)
  exact ge.trans (le_add_of_nonneg_right (mul_nonneg sp.le last))

/-- The output of the reduction prior to using classification. -/
structure Critical {G : Type u} [Group G] [Fintype G] (k X : ℝ) (S : Finset G)
    (v : G → ℝ) : Prop where
  nonabelian : ¬ IsMulCommutative G
  lower : 10^20 ≤ k
  big : k < log X
  integral : ∃ m : ℕ, X = m
  xpos : 1 ≤ X
  size : log (Nat.card G) ≤ X
  minimal : MinimalOrder.{u} (k * log X) X (Nat.card G)
  optimal : Extremal (baseCost (k * log X) (log (Nat.card G))) (slope (k * log X) X) S
  mean : ∑ x, v x = 0
  norm : l2Norm v = inverseGap S
  long : exp (cost (k * log X) X S) < inverseGap S
  large : k * log X < log ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)
  first : S = dispBall v 1
  growth : ∀ s : ℝ, 1 ≤ s →
    log ((dispBall v s).card : ℝ) ≤ log (S.card : ℝ) * s ^ (log (log X)/(10^5*(k*log X)))

theorem critical_of_failure (bad : ¬ QuasipolynomialDiameter.{u}) {k : ℝ} (hk : 10^42 ≤ k) :
    ∃ (X : ℝ) (G : Type u) (_ : Group G) (_ : Fintype G) (_ : IsSimpleGroup G)
      (S : Finset G) (v : G → ℝ), Critical k X S v := by
  obtain ⟨X, intX, xp, hx, viol⟩ := large_violator bad hk
  obtain ⟨G, grp, fin, simpG, na, size, least, S, opt, high⟩ := minimal_violator viol
  have one : 1 < log X := by linarith
  have up : 0 < k * log X := mul_pos (by linarith) (by linarith)
  have sp : 0 < slope (k * log X) X := div_pos (by positivity) (log_pos one)
  obtain ⟨v, zero, norm, start, grow⟩ := extremal_growth sp opt
  refine ⟨X, G, grp, fin, simpG, S, v, na, by linarith only [hk], hx, intX, xp, size, least, opt,
    zero, norm, high, ?_, start, ?_⟩
  · apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (Vtlean.FiniteSimple.diam_pos opt.1.generates))).mpr
    apply ((exp_le_exp.mpr (cost_lower up one opt.1)).trans_lt high).trans_le
    apply le_trans _ (comparison opt.1.generates xp size).2.1
    exact le_mul_of_one_le_left ((exp_pos _).trans high).le
      (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])
  · simpa only [slope, one_div, inv_div] using grow

end BabaiDiameter
