import BabaiDiameter.Expenses.First

/-! Uniform nonalternating order bounds at the enlarged local scale. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}
open Blocks Detection
attribute [local irreducible] Length.stretch
universe u
variable {T : ι → Type u} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
  [Finite G] [Group.IsSolvable q.ker] [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}

omit [Finite G] in
theorem degree_cost (bound : DegreeBound.{u} C) (cc : 1 ≤ C)
    (r : Regime k X) (h : Chart F s (Length.stretch X) M)
    {P : Type u} [Group P] [Finite P] [IsSimpleGroup P]
    (na : ¬ IsMulCommutative P) (deg : Sections.Degree P (2*Fintype.card I^2))
    (other : ¬ IsAlternatingCopy P) :
    log (Nat.card P) ≤ (10^16*C)*log X^2 := by
  have : Nonempty I := h.model.dimension
  have o : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  have d := log_le_log (zero_lt_one.trans_le o) h.size
  rw [Length.logarithm] at d
  have t : log (2*(Fintype.card I:ℝ)) ≤ 10^8 * log X := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [d,r.log_high,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (upper bound na Fintype.card_pos deg other).trans
  have k := pow_le_pow_left₀ (log_nonneg (by linarith only [o])) t 2
  linarith only [mul_le_mul_of_nonneg_left k (zero_le_one.trans cc)]

theorem long (bound : DegreeBound.{u} C) (cc : 1 ≤ C)
    (r : Regime k X) (small : log (Nat.card G) ≤ X) (h : Chart F s (Length.stretch X) M)
    {P : Type u} [Group P] [Finite P] [IsSimpleGroup P] {g : G →* P}
    [Group.IsSolvable g.ker] (na : ¬ IsMulCommutative P) (other : ¬ IsAlternatingCopy P)
    (l : Lifts.Lift F s g) : log (Nat.card P) ≤ (10^16*C)*log X^2 :=
  degree_cost bound cc r h na (simple_section r small h na l) other

end BabaiDiameter.Expenses
