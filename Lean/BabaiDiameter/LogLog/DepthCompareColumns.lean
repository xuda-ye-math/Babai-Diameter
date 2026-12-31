import BabaiDiameter.LogLog.DepthCompareGraph

/-! A derived length bound for the simultaneous column action. The small parameter
comes from the largest coordinate, independently of the number of columns. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Blocks Phases Real
open scoped commutatorElement

namespace Comparison

theorem permutation_size {J : Type} [Fintype J] [Nonempty J] {P : ℝ}
    (le : (Fintype.card J:ℝ) ≤ P) : log (Nat.card (Equiv.Perm J)) ≤ P^2 := by
  have jp : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Nat.card_perm,Nat.card_eq_fintype_card]
  apply (log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_le.mpr (Nat.factorial_le_pow _))).trans
  rw [Nat.cast_pow,Real.log_pow,pow_two]
  exact (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos jp).trans
    (show (Fintype.card J:ℝ)-1 ≤ P by linarith)) jp.le).trans
      (mul_le_mul_of_nonneg_right le (jp.le.trans le))

theorem aut_size {L : Type} [Group L] [Finite L] {n : ℕ} {P : ℝ}
    (two : 2 ≤ P) (size : Nat.card L ≤ 2*n^2) (le : (n:ℝ) ≤ P) :
    log (Nat.card (MulAut L)) ≤ 18 * log P ^ 2 := by
  have small : (Nat.card L:ℝ) ≤ P^3 := by
    apply (Nat.cast_le.mpr size).trans
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_succ' P 2]
    exact mul_le_mul two (pow_le_pow_left₀ (Nat.cast_nonneg _) le _) (sq_nonneg _) (by linarith)
  have b := log_le_log (Nat.cast_pos.mpr Nat.card_pos) small
  rw [log_pow,Nat.cast_ofNat] at b
  exact (Layers.automorphisms L).trans (by
    linarith only [pow_le_pow_left₀ (Layers.card_log L) b 2])

theorem budget (s : Scales) :
    Length.total (18 * log (s.P:ℝ) ^ 2) + 2 ≤ ⌈10^7*s.ℓ⌉₊ := by
  have big : 19 ≤ log (s.P:ℝ) := by linarith only [s.W_large,s.W_le_logP]
  have hi : 1 + 18 * log (s.P:ℝ) ^ 2 ≤ log (s.P:ℝ) ^ 3 := by
    linarith only [one_le_pow₀ (n:=2) (show 1 ≤ log (s.P:ℝ) by linarith),
      mul_le_mul_of_nonneg_right big (sq_nonneg (log (s.P:ℝ)))]
  have cost := log_le_log (by positivity) hi
  rw [log_pow,Nat.cast_ofNat] at cost
  have nn : 0 ≤ log (1 + 18 * log (s.P:ℝ) ^ 2) :=
    log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_ofNat,Length.total]
  linarith only [cost,s.ℓ_large,s.loglogP_upper,Nat.le_ceil (10^7*s.ℓ),
    Nat.floor_le (by positivity : 0 ≤ 10^6 * (1 + log (1 + 18 * log (s.P:ℝ) ^ 2)))]

theorem product_end {J : Type} {L : J → Type} [∀ y, Group (L y)] [∀ y, Finite (L y)]
    {m : ℕ} (K : Subgroup (∀ y, L y)) (done : Layers.term K m = ⊥)
    {X : ℝ} (size : ∀ y, log (Nat.card (L y)) ≤ X) :
    Layers.term K (min m (Length.total X)) = ⊥ := by
  rcases le_total m (Length.total X) with le | le
  · rw [min_eq_left le,done]
  rw [min_eq_right le]
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  funext y
  let p := Pi.evalMonoidHom L y
  have sol : Layers.term (K.map p) m = ⊥ := by rw [← Layers.map,done,Subgroup.map_bot]
  have : Group.IsSolvable (K.map p) := Lifts.soluble sol
  have eq := Length.end_subgroup (size y) (K.map p)
  rw [← Layers.map,Subgroup.map_eq_bot_iff] at eq
  exact MonoidHom.mem_ker.mp (eq hx)

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [DecidableEq J]
  {s : Scales} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {D : Subgroup G} {e : I → J} {σ : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G}

variable [Fintype J]

theorem target_size (h : Columns.Setting V 1 s.P D M e σ χ)
    (w : Columns.Common V 1 s.P D χ T R) :
    log (Nat.card (Columns.Target χ T)) ≤ (s.P:ℝ)^2 := by
  apply (h.target_size w.small).trans
  rw [pow_two]
  exact mul_le_mul (by linarith only [s.P_large]) h.chart.size (Nat.cast_nonneg _) s.Pp.le

omit [Fintype J] in
theorem target_end (h : Columns.Setting V 1 s.P D M e σ χ)
    (w : Columns.Common V 1 s.P D χ T R)
    {m : ℕ} (K : Subgroup (Columns.Target χ T)) (done : Layers.term K m = ⊥) :
    Layers.term K (min m (Length.total (18 * log (s.P:ℝ) ^ 2))) = ⊥ := by
  have : ∀ y, Finite (Columns.colGroup χ y T) := h.finite w.small
  apply product_end (L:=fun y => MulAut (Columns.colGroup χ y T)) K done
  intro y
  exact aut_size h.chart.two (h.order w.small y)
    ((Nat.cast_le.mpr (dim_le y)).trans h.chart.size)

end Comparison
end BabaiDiameter.LogLog.Depth
