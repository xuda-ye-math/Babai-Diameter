import BabaiDiameter.LogLog.WindowPrefixCosts

/-! Changing the walk alphabet by adjoining a letter and its inverse. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Real Vtlean.NonVN Prefix

theorem prefix_transfer {G : Type} [Group G] [Fintype G] [DecidableEq G] {k X : ℝ}
    (reg : Regime k X) (A : Finset G) (a : Admissible A) (x : G)
    (a' : Admissible (insert x (insert x⁻¹ A))) (v : G → ℝ) (small : Matrix.l2Norm v ≤ 2)
    {b B E : ℝ} (lo : 0 ≤ b) (hi : b ≤ X ^ 8) (room : b + X ^ 2 ≤ B)
    (floor : Real.exp (-3 * X) ≤ E)
    (base : energy v (referenceLaw reg a) x B 0 ≤ E) :
    energy v (referenceLaw reg a') x b 0 ≤ radiusScale k X ^ 410 * E := by
  have pos := (exp_pos _).trans_le floor
  let n := cutoff k X
  let t := √(2 * E)
  let p := fun g => t < orb v x g
  let q := fun g => depth t n < orb v x g
  have before : (referenceLaw reg a).pr p ≤ exp (-B) :=
    old_tail ((add_nonneg lo (sq_nonneg _)).trans room) pos base
  have prob : (referenceLaw reg a').pr q ≤ 2 * walkScale k X * n * (referenceLaw reg a).pr p +
      survival (2 * walkScale k X) ^ n :=
    probability (A := A) (x := x) reg.twice_walkScale ⟨1, a.unit⟩ ⟨1, a'.unit⟩ v
      (sqrt_nonneg _) n
  have tilted : exp b * (referenceLaw reg a').pr q ≤ 2 * E := by
    apply (mul_le_mul_of_nonneg_left prob (exp_pos _).le).trans
    rw [mul_add, two_mul E]
    apply add_le_add _ ((tilt_survival reg hi).trans floor)
    have wp := zero_lt_one.trans reg.walkScale_large
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left before
      (by positivity : 0 ≤ 2 * walkScale k X * (n : ℝ))) (exp_pos _).le).trans
      ((tilt_prefix reg room).trans floor)
  apply (new_bound (t := depth t n) small lo).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left tilted (by norm_num : (0 : ℝ) ≤ 16))).trans
  rw [depth, mul_pow, show t ^ 2 = 2 * E from sq_sqrt (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (factor reg) pos.le)
  unfold n
  exact le_of_eq (by ring)

end BabaiDiameter.LogLog.Window
