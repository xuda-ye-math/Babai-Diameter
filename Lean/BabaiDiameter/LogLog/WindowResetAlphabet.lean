import BabaiDiameter.LogLog.WindowResetEnergy

/-! Enlarging the uniform alphabet. Only the starting atom of the walk is needed. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Window
open Matrix Finset Real Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G]

omit [Group G] [Fintype G] in
theorem insert_mean_le [DecidableEq G] {A : Finset G} {x : G}
    {ne : A.Nonempty} {ne' : (insert x A).Nonempty} {f : G → ℝ} {C : ℝ}
    (h : (unifOn A ne).ex f ≤ C) (hx : f x ≤ C) :
    (unifOn (insert x A) ne').ex f ≤ C := by
  rw [ex_unifOn] at h ⊢
  by_cases member : x ∈ A
  · rwa [insert_eq_of_mem member]
  have cp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  rw [div_le_iff₀ cp] at h
  rw [sum_insert member, card_insert_of_notMem member, Nat.cast_add, Nat.cast_one,
    div_le_iff₀ (by positivity)]
  linarith only [h, hx]

theorem enlarged_energy [DecidableEq G] {A : Finset G} {x : G}
    {ne : A.Nonempty} {ne' : (insert x (insert x⁻¹ A)).Nonempty}
    (w : G → ℝ) {T C : ℝ} (old : T * stepEnergy (unifOn A ne) w ≤ C)
    (new : T * displacement w x ^ 2 ≤ C) :
    T * stepEnergy (unifOn (insert x (insert x⁻¹ A)) ne') w ≤ C := by
  rw [stepEnergy, ← Law.ex_const_mul] at old ⊢
  have hn : (insert x⁻¹ A).Nonempty := insert_nonempty _ _
  exact insert_mean_le (ne := hn) (insert_mean_le old (by rw [displacement_inv]; exact new)) new

variable {k X : ℝ} (reg : Regime k X)
include reg

theorem reference_at_one {A : Finset G} (a : Admissible A) {b : ℝ} (lo : X^2 ≤ b) :
    Dominated (Law.pure 1) (referenceLaw reg a) (exp b) := by
  have wp := zero_lt_one.trans reg.twice_walkScale
  have upper : 2 * walkScale k X ≤ exp b := by
    have cost := reg.short_word_cost (m := 1) le_rfl (by linarith only [reg.xpos])
    exact (le_mul_of_one_le_right wp.le (one_le_pow₀ (by norm_num))).trans
      (cost.trans (exp_le_exp.mpr lo))
  have p : 1 / (2 * walkScale k X) ≤ (referenceLaw reg a).mass 1 :=
    geometric_origin _ reg.twice_walkScale
  rw [div_le_iff₀ wp, mul_comm] at p
  exact Dominated.of_point _ (exp_pos _).le
    (p.trans (mul_le_mul_of_nonneg_right upper (Law.mass_nonneg _ _)))

theorem displacement_at_one {A : Finset G} (a : Admissible A) {b : ℝ} (lo : X^2 ≤ b)
    (w : G → ℝ) (x : G) :
    displacement w x ^ 2 ≤ energy w (referenceLaw reg a) x b 0 := by
  have h := le_cappedMax ((sq_nonneg _).trans lo) (reference_at_one reg a lo) (quadratic w x 0)
  simpa only [Law.ex_pure, quadratic, add_zero, one_mul, inv_one, mul_one, energy] using h

theorem letter_cost {E : ℝ} (top : E ≤ 1 / radiusScale k X ^ 4000) :
    X^5 * walkScale k X * (radiusScale k X ^ 410 * E) ≤ (1/X)^2 := by
  have xp := reg.positive
  have q1 : 1 ≤ radiusScale k X := by linarith only [reg.scale_large]
  have qp : 0 < radiusScale k X := zero_lt_one.trans_le q1
  rw [walkScale_eq, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left top
    (by positivity : 0 ≤ X^5 * radiusScale k X ^ 200 * radiusScale k X ^ 410)).trans
  rw [← mul_div_assoc, mul_one, div_pow, one_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  let Q := radiusScale k X
  calc
    _ = X^7 * Q^610 := by
      rw [show (7:ℕ) = 5+2 from rfl, pow_add, show (610:ℕ) = 200+410 from rfl, pow_add]
      unfold Q
      ring
    _ ≤ Q * Q^610 :=
      mul_le_mul_of_nonneg_right (reg.dominates_fixed (by decide)) (pow_nonneg qp.le _)
    _ = Q^611 := (pow_succ' Q 610).symm
    _ ≤ Q^4000 := pow_le_pow_right₀ q1 (by decide)

end BabaiDiameter.LogLog.Window
