import BabaiDiameter.Reduction.Critical
import BabaiDiameter.Bounds.SmallOrder
import BabaiDiameter.Bounds.Alternating

set_option autoImplicit false

namespace BabaiDiameter
open Real
universe u

def IsAlternatingCopy (G : Type u) [Group G] : Prop :=
  ∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))

theorem critical_not_alternating {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G]
    {k X : ℝ} {S : Finset G} {v : G → ℝ} (h : Critical k X S v) {c : ℕ}
    (poly : ∀ m : ℕ, 5 ≤ m → ∀ A : Set (alternatingGroup (Fin m)),
      Subgroup.closure A = ⊤ → (SimpleGraph.mulCayley A).diam ≤ m ^ c)
    (enough : (↑(3*c) : ℝ) ≤ k) : ¬ IsAlternatingCopy G := by
  rintro ⟨n, hn, ⟨e⟩⟩
  have gen := h.optimal.1.generates
  have bound := alternating_branch poly hn e _ gen
  have dp : 0 < ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) :=
    Nat.cast_pos.mpr (Vtlean.FiniteSimple.diam_pos gen)
  have d := log_le_log dp (Nat.cast_le.mpr bound)
  rw [Nat.cast_pow, log_pow] at d
  have lr : log (scale (Nat.card G)) ≤ log X := by
    have hp : 0 < log (Nat.card G : ℝ) := log_pos (by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card)
    have le : (scale (Nat.card G) : ℝ) ≤ X := by
      obtain ⟨m, rfl⟩ := h.integral
      exact Nat.cast_le.mpr (Nat.ceil_le.mpr h.size)
    exact log_le_log (hp.trans_le (Nat.le_ceil _)) le
  exact h.large.not_ge (d.trans
    ((mul_le_mul_of_nonneg_left lr (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right enough (log_nonneg h.xpos))))

end BabaiDiameter

namespace BabaiDiameter
open Real
universe u

/-- A common counterexample outside both the alternating and the small-order cases.
The threshold K and the constant C are chosen before X and G. -/
theorem large_nonalt_of_failure
    (bad : ¬ QuasipolynomialDiameter.{u}) (K C : ℝ) (hc : 0 ≤ C) :
    ∃ (k X : ℝ) (G : Type u) (_ : Group G) (_ : Fintype G) (_ : IsSimpleGroup G)
      (S : Finset G) (v : G → ℝ), K ≤ k ∧ Critical k X S v ∧ ¬ IsAlternatingCopy G ∧
        C * log X ^ 2 < log (Nat.card G) := by
  obtain ⟨c, poly⟩ := alternating_polynomial
  let k := max (max K (10^42:ℝ)) (max (↑(3*c) : ℝ) (10^17 * sqrt C))
  obtain ⟨X, G, grp, fin, simpG, S, v, h⟩ := critical_of_failure bad (show 10^42 ≤ k from
    (le_max_right _ _).trans (le_max_left _ _))
  refine ⟨k, X, G, grp, fin, simpG, S, v, (le_max_left _ _).trans (le_max_left _ _),
    h, critical_not_alternating h poly ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  by_contra! small
  have d := small_order h.nonabelian h.optimal.1.generates h.xpos hc small
  have enough : 10^17 * sqrt C ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  exact h.large.not_ge (d.trans (mul_le_mul_of_nonneg_right enough (log_nonneg h.xpos)))

end BabaiDiameter
