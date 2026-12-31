import BabaiDiameter.LogLog.CycloRadius

/-! The gap and entrywise upper bound force every conjugate into the unit disk. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Real Module.End

variable {D Z n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {f : ℤ[X]} {z : ℂ}

private theorem lower_exponent {a b m : ℕ} (ha : 0 < a) (hm : 4 ≤ m) (hb : a^m ≤ b) :
    a^4 ≤ b := (Nat.pow_le_pow_right ha hm).trans hb

theorem exclude_gap (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z)
    {M : ℝ} (big : 1 < M) (gap : 1 ≤ 1000*(D:ℝ)^4 * Real.log M)
    (limit : (Z:ℝ)^6 * Real.log M ≤ 22*(Z:ℝ)^2) : False := by
  have d : 0 < D := by omega
  have d4 : (D:ℝ)^4 ≤ Z := by
    have h : D^4 ≤ Z := lower_exponent d (by decide : 4 ≤ 1000) small
    exact_mod_cast h
  have zp : (22000:ℝ) < Z := by exact_mod_cast (show 22000 < Z by omega)
  have one : (1:ℝ) ≤ Z := by linarith only [zp]
  have z3 := zp.trans_le (le_self_pow₀ one (by decide : 3 ≠ 0))
  have low : 1 ≤ 1000*(Z:ℝ)*Real.log M := gap.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d4 (by norm_num)) (Real.log_pos big).le)
  linarith only [mul_lt_mul_of_pos_right z3 (show 0 < (Z:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right low (show 0 ≤ (Z:ℝ)^6 by positivity),
    mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg Z)]

theorem bounded_roots (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z)
    (dim : n ≤ 2*Z) (mon : f.Monic) (irr : Irreducible f) (deg : f.natDegree ≤ D)
    (eig : ∀ z : ℂ, aeval z f = 0 → (complexify n A).HasEigenvalue z)
    (bound : ∀ i j, |(((A^(Z^6)) i j : ℚ):ℝ)| ≤ Real.exp (20*(Z:ℝ)^2)) :
    ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ 1 := by
  intro z hz
  by_contra! big
  obtain ⟨t,mem,top⟩ := Set.exists_max_image (f.rootSet ℂ) (fun t => ‖t‖)
    (f.rootSet_finite ℂ) ⟨z,mem_rootSet.mpr ⟨mon.ne_zero,hz⟩⟩
  have all (u : ℂ) (hu : aeval u f = 0) : ‖u‖ ≤ ‖t‖ := top u (mem_rootSet.mpr ⟨mon.ne_zero,hu⟩)
  have gt := big.trans_le (all z hz)
  have root := (mem_rootSet.mp mem).2
  exact exclude_gap d2 large small gt (root_gap d2 f mon irr deg ‖t‖ gt all ⟨t,root,rfl⟩)
    (radius_log large dim (eig t root) gt bound)

theorem eigen_order (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z)
    (dim : n ≤ 2*Z) (inv : IsUnit A) (mon : f.Monic) (deg : f.natDegree ≤ D)
    (rel : aeval A f = 0)
    (bound : ∀ i j, |(((A^(Z^6)) i j : ℚ):ℝ)| ≤ Real.exp (20*(Z:ℝ)^2))
    (eig : (complexify n A).HasEigenvalue z) : 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2 := by
  have root := eigen_integral rel eig
  have int : IsIntegral ℤ z := ⟨f,mon,root⟩
  have le := (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd int root) mon.ne_zero).trans deg
  have monic := minpoly.monic int
  have irr := minpoly.irreducible int
  have all := bounded_roots d2 large small dim monic irr le (eigen_conjugate int eig) bound
  exact finite_order d2 _ monic irr le all z (minpoly.aeval ℤ z) (eigen_nonzero inv eig)

end BabaiDiameter.LogLog.Cyclo
