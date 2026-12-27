import BabaiDiameter.Walk.Tail
import BabaiDiameter.Energy.Comparison

/-! The upper bound at the zero center, and the uniform lower bound from
short conjugators. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {k X R b : ℝ} {A S : Finset G} {v : G → ℝ}

theorem ex_exception {α : Type*} (ν : Law α) {f : α → ℝ} {C M : ℝ}
    (p : α → Prop) (nn : 0 ≤ C) (small : ∀ x, ¬p x → f x ≤ C) (all : ∀ x, f x ≤ M) :
    ν.ex f ≤ C + M * ν.pr p := by
  classical
  rw [Law.pr_eq,← Law.ex_const_mul]
  calc
    _ ≤ ν.ex (fun x => C + M * if p x then 1 else 0) := by
      apply ν.ex_mono
      intro x
      split
      · rw [mul_one]; exact (all x).trans (le_add_of_nonneg_left nn)
      · next h => rw [mul_zero,add_zero]; exact small x h
    _ = _ := by rw [Law.ex_add,Law.ex_const]

theorem displacement_trivial (v : G → ℝ) (x : G) : displacement v x ≤ 2 * l2Norm v := by
  have t := l2Norm_sub_le (v ∘ Equiv.mulLeft x⁻¹) v
  rw [l2Norm_comp_equiv,← two_mul] at t
  exact t

theorem Regime.tail_room (h : Regime k X) (hb : b ≤ X^8) : b - X^12/2 ≤ -(2*X) := by
  have hi : 4 ≤ X := by linarith [h.large]
  have hi4 : 4 ≤ X^4 := hi.trans (le_self_pow₀ h.xpos (by decide))
  have t := mul_le_mul_of_nonneg_left hi4 (by positivity : 0 ≤ X^8)
  have d := mul_le_mul_of_nonneg_right hi h.positive.le
  have u : X^2 ≤ X^8 := pow_le_pow_right₀ h.xpos (by decide)
  linarith only [t,d,u,hb,h.positive]

theorem Regime.short_conjugate_length (h : Regime k X) :
    2 * (walkScale k X * X^12) + radiusScale k X^2 ≤ 3 * radiusScale k X^201 := by
  let Q := radiusScale k X
  have qp : 1 ≤ Q := by unfold Q; linarith [h.scale_large]
  have step := mul_le_mul_of_nonneg_left (h.dominates_fixed (show 12 ≤ 10^20 by norm_num))
    (show 0 ≤ walkScale k X by linarith [h.walkScale_large])
  rw [walkScale_eq, ← pow_succ] at step
  rw [walkScale_eq]
  change 2 * (Q^200 * X^12) + Q^2 ≤ 3 * Q^201
  change Q^200 * X^12 ≤ Q^201 at step
  linarith only [step, pow_le_pow_right₀ qp (by decide : 2 ≤ 201)]

theorem Regime.absorb_error (h : Regime k X) (rp : 1 ≤ R) :
    (3 * radiusScale k X^201 * R)^2 + 4 ≤ (R * radiusScale k X^205)^2 / 2 := by
  let Q := radiusScale k X
  have qp : 100 ≤ Q := by unfold Q; linarith [h.scale_large]
  have q1 : 1 ≤ Q := by linarith
  have lb : 1 ≤ (Q^201*R)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ q1) rp)
  have large : 26 ≤ Q^8 := (by linarith : 26 ≤ Q).trans (le_self_pow₀ q1 (by decide))
  have est := mul_le_mul_of_nonneg_left large (sq_nonneg (Q^201*R))
  change (3 * Q^201 * R)^2 + 4 ≤ (R * Q^205)^2 / 2
  rw [show (R * Q^205)^2 = (Q^201*R)^2 * Q^8 by ring, mul_assoc 3, mul_pow 3]
  linarith only [lb,est]

theorem Critical.energy_upper [Nontrivial G]
    (h : Critical k X S v) (rp : 1 ≤ R) (aux : Auxiliary (displacementBalls v) S R X A)
    {x : G} (word : x ∈ ball A (radiusScale k X^2)) (hb : 0 ≤ b) (hi : b ≤ X^8) :
    energy v (referenceLaw h.regime aux.admissible) x b 0 ≤
      (R * radiusScale k X^205)^2 / 2 := by
  have reg := h.regime
  have xp := reg.positive
  have wp : 0 < walkScale k X := zero_lt_one.trans reg.walkScale_large
  have qp : 0 < radiusScale k X := exp_pos _
  have r0 := zero_le_one.trans rp
  apply cappedMax_le hb
  intro ν dom
  let p := fun g => g ∉ ball A (walkScale k X * X^12)
  have inside (g : G) (hg : ¬p g) :
      quadratic v x 0 g ≤ (3 * radiusScale k X^201 * R)^2 := by
    have len := (wordBalls A).conjugate (by positivity : 0 ≤ walkScale k X*X^12) (sq_nonneg _)
      (not_not.mp hg) word
    have inc := word_subset_disp r0 (by positivity : 0 ≤ 3 * radiusScale k X^201) aux.sub
    rw [quadratic, add_zero]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) (mem_dispBall.mp
      (inc (ball_mono reg.short_conjugate_length len))) _
  have all (g : G) : quadratic v x 0 g ≤ (2 * exp X)^2 := by
    rw [quadratic,add_zero]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) ((displacement_trivial _ _).trans
      (mul_le_mul_of_nonneg_left h.norm_le_exp (by norm_num))) _
  have pt : ν.pr p ≤ exp (-(2*X)) :=
    (reference_tail reg aux.admissible dom).trans (exp_le_exp.mpr (reg.tail_room hi))
  have mul : (2 * exp X)^2 * ν.pr p ≤ 4 := by
    apply (mul_le_mul_of_nonneg_left pt (sq_nonneg _)).trans
    rw [exp_neg, two_mul X, exp_add, ← div_eq_mul_inv]
    exact le_of_eq (by field_simp; ring)
  exact ((ex_exception ν p (sq_nonneg _) inside all).trans (add_le_add le_rfl mul)).trans
    (reg.absorb_error rp)

theorem Critical.energy_lower [IsSimpleGroup G] (h : Critical k X S v)
    (aux : Auxiliary (displacementBalls v) S R X A) {x : G} (hx : x ≠ 1)
    (hb : X^2 ≤ b) {z : G → ℝ} (hz : l2Norm z ≤ l2Norm v / 4) :
    (budgetRadius k X S / (2*budgetCap k X))^2 ≤
      energy v (referenceLaw h.regime aux.admissible) x b z := by
  obtain ⟨g,hg,lb⟩ := h.movement_all aux.admissible.generates hx hz
  have dom := (reference_translation h.regime aux.admissible aux.small hg).2.mono (exp_le_exp.mpr hb)
  have le := le_cappedMax ((sq_nonneg _).trans hb) dom (quadratic v x z)
  rw [Law.ex_pure,quadratic] at le
  have cp : 0 < budgetCap k X := exp_pos _
  have dp : 0 ≤ budgetRadius k X S := Nat.cast_nonneg _
  refine (pow_le_pow_left₀ (by positivity) (le_trans ?_ lb) _).trans le
  field_simp
  linarith

end BabaiDiameter
