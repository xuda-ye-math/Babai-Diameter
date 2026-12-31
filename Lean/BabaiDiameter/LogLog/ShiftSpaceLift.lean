import BabaiDiameter.LogLog.ShortSums

/-! Centered rational lifts of characters on a finite group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Finset

abbrev Torus := AddCircle (1 : ℝ)

theorem centered (y : Torus) : ∃ t : ℝ, (t : Torus) = y ∧ |t| = ‖y‖ := by
  refine QuotientAddGroup.induction_on y ?_
  intro t
  have z : ((↑(round t) : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round t, by rw [zsmul_eq_mul, mul_one]⟩
  exact ⟨t - ↑(round t), by rw [AddCircle.coe_sub, z, sub_zero], UnitAddCircle.norm_eq.symm⟩

variable {M : Type} [AddCommGroup M] [Finite M] (χ : M →+ Torus) (x : M)

theorem lift_exists :
    ∃ q : ℚ, ((q : ℝ) : Torus) = χ x ∧ |(q : ℝ)| = ‖χ x‖ ∧
      ∃ z : ℤ, (Nat.card M : ℚ) * q = z := by
  obtain ⟨t, ht, abs⟩ := centered (χ x)
  have zero : Nat.card M • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  have z : ((Nat.card M • t : ℝ) : Torus) = 0 := by
    rw [AddCircle.coe_nsmul, ht, ← map_nsmul, zero, map_zero]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp z
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  have p : Nat.card M ≠ 0 := Nat.card_pos.ne'
  let q := (k : ℚ) / Nat.card M
  have eq : (q : ℝ) = t := by
    rw [show q = (k : ℚ) / Nat.card M from rfl, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast, hk, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr p)]
  exact ⟨q, by rw [eq, ht], by rw [eq, abs], k, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p)⟩

noncomputable def lift : ℚ := Classical.choose (lift_exists χ x)

theorem lift_coe : ((lift χ x : ℝ) : Torus) = χ x :=
  (Classical.choose_spec (lift_exists χ x)).1

theorem lift_abs : |(lift χ x : ℝ)| = ‖χ x‖ :=
  (Classical.choose_spec (lift_exists χ x)).2.1

theorem lift_int : ∃ z : ℤ, (Nat.card M : ℚ) * lift χ x = z :=
  (Classical.choose_spec (lift_exists χ x)).2.2

/-- When both sides are in the interior of a fundamental interval, a signed relation lifts. -/
theorem lift_sum {A : Type} (S : Finset A) (g : A → M) (c : A → ℤ) {ρ : ℝ}
    (short : (S.card : ℝ) * ρ < 1 / 2) (tiny : ρ < 1 / 2) (hx : ‖χ x‖ ≤ ρ)
    (small : ∀ s ∈ S, ‖χ (g s)‖ ≤ ρ) (hc : ∀ s ∈ S, |c s| ≤ 1)
    (eq : ∑ s ∈ S, c s • g s = x) :
    ∑ s ∈ S, c s • lift χ (g s) = lift χ x := by
  let f := (Rat.castHom ℝ).toAddMonoidHom
  let p := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp f
  have val (a : M) : p (lift χ a) = χ a := lift_coe χ a
  have bound (s : A) (hs : s ∈ S) : ‖f (c s • lift χ (g s))‖ ≤ ρ := by
    rw [map_zsmul]
    have le : ‖c s‖ ≤ 1 := by
      rw [Int.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast hc s hs
    apply (norm_zsmul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) le).trans
    rw [Real.norm_eq_abs]
    exact (lift_abs χ _).le.trans (small s hs)
  have total : |f (∑ s ∈ S, c s • lift χ (g s))| < 1 / 2 := by
    rw [map_sum, ← Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans_lt
    apply (sum_le_sum bound).trans_lt
    rwa [sum_const, nsmul_eq_mul]
  have inside (t : ℝ) (h : |t| < 1 / 2) : t ∈ Set.Ico (-(1 / 2)) (-(1 / 2) + 1) :=
    ⟨(abs_lt.mp h).1.le, by linarith [(abs_lt.mp h).2]⟩
  apply Rat.cast_injective (α := ℝ)
  apply AddCircle.injOn_coe_Ico 1 (-(1 / 2)) (inside _ total)
    (inside _ (((lift_abs χ x).le.trans hx).trans_lt tiny))
  change p _ = p (lift χ x)
  rw [map_sum, val, ← eq, map_sum]
  exact sum_congr rfl fun s _ => by rw [map_zsmul, val, map_zsmul]

end BabaiDiameter.LogLog.ShiftSpace
