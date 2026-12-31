import BabaiDiameter.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.IndexNormal

/-! The logarithms in the target are positive, including for the smallest groups. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup
universe u

variable {G : Type u} [Group G] [Finite G]

theorem nine_le_order [IsSimpleGroup G] (na : ¬ IsMulCommutative G) : 9 ≤ Nat.card G := by
  obtain ⟨g,hg⟩ : ∃ g : G, g⁻¹ ≠ g := by
    by_contra! h
    exact na ⟨⟨fun x y => by
      calc
        x * y = (x * y)⁻¹ := (h _).symm
        _ = y * x := by rw [mul_inv_rev,h,h]⟩⟩
  have gn : g ≠ 1 := by rintro rfl; exact hg inv_one
  have high : 3 ≤ Nat.card (zpowers g) := by
    rw [Nat.card_zpowers]
    have lo := orderOf_pos g
    have n1 := mt orderOf_eq_one_iff.mp gn
    have n2 : orderOf g ≠ 2 := by
      intro he
      have q := pow_orderOf_eq_one g
      rw [he,sq] at q
      exact hg (inv_eq_of_mul_eq_one_right q)
    omega
  have proper : zpowers g ≠ ⊤ := by
    intro he
    let _ : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,he⟩
    exact na IsCyclic.isMulCommutative
  have li : 3 ≤ (zpowers g).index := by
    have lo : 0 < (zpowers g).index := index_pos
    have n1 := mt index_eq_one.mp proper
    have n2 : (zpowers g).index ≠ 2 := by
      intro he
      let _ := normal_of_index_eq_two he
      exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal (zpowers g)).elim
        (zpowers_ne_bot.mpr gn) proper
    omega
  exact (Nat.mul_le_mul li high).trans_eq (index_mul_card _)

theorem scale_ge_three [IsSimpleGroup G] (na : ¬ IsMulCommutative G) :
    3 ≤ scale (Nat.card G) := by
  change 2 < ⌈log (Nat.card G : ℝ)⌉₊
  rw [Nat.lt_ceil, Nat.cast_ofNat]
  apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr Nat.card_pos)).mpr
  have h : (9 : ℝ) ≤ Nat.card G := by exact_mod_cast nine_le_order na
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  nlinarith [exp_one_lt_three,exp_pos 1]

theorem one_lt_log {X : ℝ} (hx : 3 ≤ X) : 1 < log X :=
  (lt_log_iff_exp_lt (by linarith)).mpr (exp_one_lt_three.trans_le hx)

theorem loglog_pos {X : ℝ} (hx : 3 ≤ X) : 0 < log (log X) :=
  log_pos (one_lt_log hx)

theorem le_scale [IsSimpleGroup G] (na : ¬ IsMulCommutative G) :
    3 ≤ (scale (Nat.card G) : ℝ) := by exact_mod_cast scale_ge_three na

theorem diam_range [Nontrivial G] {S : Set G} (gen : closure S = ⊤) :
    0 < ((SimpleGraph.mulCayley S).diam : ℝ) ∧ (SimpleGraph.mulCayley S).diam < Nat.card G := by
  obtain ⟨A,rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨Nat.cast_pos.mpr (Vtlean.FiniteSimple.diam_pos gen),
    Vtlean.FiniteSimple.diam_lt_order gen⟩

noncomputable def height (X : ℝ) : ℝ := log X * log (log X)

theorem height_pos {X : ℝ} (hx : 3 ≤ X) : 0 < height X :=
  mul_pos (lt_trans zero_lt_one (one_lt_log hx)) (loglog_pos hx)

theorem loglog_min {X : ℝ} (hx : 3 ≤ X) : log (log 3) ≤ log (log X) :=
  log_le_log (lt_trans zero_lt_one (one_lt_log le_rfl)) (log_le_log (by norm_num) hx)

theorem height_min {X : ℝ} (hx : 3 ≤ X) : log (log 3) ≤ height X :=
  (loglog_min hx).trans (le_mul_of_one_le_left (loglog_pos hx).le (one_lt_log hx).le)

theorem power_eq {X : ℝ} (hx : 3 ≤ X) (C : ℝ) :
    X ^ (C * log (log X)) = exp (C * height X) := by
  rw [rpow_def_of_pos (by linarith : 0 < X)]
  unfold height
  congr 1
  ring

end BabaiDiameter.LogLog
