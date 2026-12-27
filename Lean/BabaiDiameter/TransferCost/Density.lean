import BabaiDiameter.TransferCost.Radii

/-! Applying the minimal counterexample estimate to the unrecorded large coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
variable {H : Type u} [Group H] [Fintype H] [IsSimpleGroup H] {v : H → ℝ} {A : Finset H}

noncomputable def threshold (X : ℝ) (A : Finset H) :=
  log A.card / (log X^6 * log (Nat.card H))

variable (h : Critical k X A v)
include h

theorem threshold_nn : 0 ≤ threshold X A :=
  div_nonneg h.optimal.1.positive.le (mul_nonneg (by positivity) (card_log _))

omit [Group G] in
theorem pays (sz : log (Nat.card G) ≤ log (Nat.card H)) :
    threshold X A * log (Nat.card G) ≤ log A.card / log X^6 := by
  have b := h.group_large
  have nz : log (Nat.card H) ≠ 0 := by linarith
  apply (mul_le_mul_of_nonneg_left sz (threshold_nn h)).trans_eq
  rw [threshold,div_mul_eq_div_div,div_mul_cancel₀ _ nz]

theorem dense_limit {B : Type u} [Group B] [Fintype B] [IsSimpleGroup B]
    {F : BallSystem B} (na : ¬ IsMulCommutative B) (good : Admissible (F.sets t))
    (shrink : log (Nat.card B) ≤ (1-1/2^100)*log (Nat.card H))
    (d : threshold X A * log (Nat.card B) ≤ log (F.sets t).card) :
    ((SimpleGraph.mulCayley (F.sets t : Set B)).diam:ℝ) ≤ shortRadius k X A 2000 := by
  have u : log X ≤ k*log X :=
    le_mul_of_one_le_left h.regime.log_pos.le (by linarith only [h.lower])
  have bp : 0 < log (Nat.card B) := Real.log_pos (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card)
  exact smaller_diameter (by linarith only [h.log_large]) u h.xpos h.size h.minimal h.optimal.1
    na good shrink ((le_div_iff₀ bp).mpr d)

theorem point_lift (d : Setup C X L V s q) (l : L^6 ≤ radiusScale k X)
    (sr : s ≤ radiusScale k X^30)
    (shrink : log (Nat.card (∀ i, T i)) ≤ (1-1/2^100)*log (Nat.card H))
    (i : ι) (e : Dense V q (L^2*s) (threshold X A) i) (y : T i) :
    y ∈ (point V q i).sets (shortRadius k X A 1900) := by
  let : Fintype (T i) := Fintype.ofFinite _
  have a := dense_limit h (F:=point V q i) (d.na i) d.letters (size_one shrink i) e
  have m := (Vtlean.FiniteSimple.diam_le_iff d.letters.generates (nn _ _ _ _)).mp a y
  apply (point V q i).mono _
    ((point V q i).words (mul_nonneg (sq_nonneg _) d.sn) (nn _ _ _ _) (Finset.Subset.refl _) m)
  exact (mul_le_mul_of_nonneg_left (poly_fit h d.param l d.sn sr (by decide : 2 ≤ 6))
    (nn _ _ _ _)).trans (exchange h (by norm_num))

end BabaiDiameter.TransferCost
