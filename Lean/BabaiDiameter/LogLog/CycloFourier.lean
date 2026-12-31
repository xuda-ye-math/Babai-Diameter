import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Finite Fourier extraction for an ordinary polynomial, and cancellation
of the complete periods of an off-diagonal frequency. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset

variable {D N b : ℕ} {z w : ℂ}

theorem finite_fourier (P : ℂ[X]) (deg : P.natDegree < D)
    (hz : IsPrimitiveRoot z D) (a : ℂ) {k : ℕ} (hk : k < D) :
    (∑ j ∈ range D, P.eval (a * z^j) / (z^k)^j) = P.coeff k * a^k * (D:ℂ) := by
  have nz := pow_ne_zero k (hz.ne_zero (by omega))
  have step (j : ℕ) : P.eval (a * z^j) / (z^k)^j =
      ∑ l ∈ range D, P.coeff l * a^l * (z^l / z^k)^j := by
    rw [eval_eq_sum_range' deg,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_pow,div_pow,← pow_mul,← pow_mul,Nat.mul_comm j l]
    ring
  simp_rw [step]
  rw [sum_comm,sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [← mul_sum,div_self nz,one_geom_sum]
  intro l hl bad
  have ne : z^l / z^k ≠ 1 := by
    rw [Ne,div_eq_one_iff_eq nz]
    exact fun e => bad (hz.pow_inj (mem_range.mp hl) hk e)
  rw [← mul_sum,geom_sum_eq ne,div_pow,← pow_mul,← pow_mul,Nat.mul_comm l D,
    Nat.mul_comm k D,pow_mul,pow_mul,hz.pow_eq_one]
  simp

theorem coefficient_disk (P : ℂ[X]) (deg : P.natDegree < D)
    {B C : ℝ} (pos : 0 ≤ B) (bound : ∀ t : ℂ, ‖t‖ ≤ B → ‖P.eval t‖ ≤ C) (k : ℕ) :
    ‖P.coeff k‖ * B^k ≤ C := by
  have dp : 0 < D := (Nat.zero_le _).trans_lt deg
  by_cases hk : k < D
  · let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑D)
    have prim : IsPrimitiveRoot z D := Complex.isPrimitiveRoot_exp D dp.ne'
    have u := Complex.norm_eq_one_of_pow_eq_one prim.pow_eq_one dp.ne'
    have lim (j : ℕ) : ‖P.eval ((B:ℂ)*z^j) / (z^k)^j‖ ≤ C := by
      rw [norm_div,norm_pow,norm_pow,u,one_pow,one_pow,div_one]
      apply bound
      rw [norm_mul,norm_pow,u,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
    have e := (norm_sum_le (range D) (fun j => P.eval ((B:ℂ)*z^j) / (z^k)^j)).trans
      (sum_le_sum fun j _ => lim j)
    rw [finite_fourier P deg prim _ hk,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,sum_const,card_range,nsmul_eq_mul,
      mul_comm (D:ℝ) C] at e
    exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr dp : (0:ℝ)<D)).mp e
  rw [coeff_eq_zero_of_natDegree_lt (deg.trans_le (not_lt.mp hk)),norm_zero,zero_mul]
  exact (norm_nonneg _).trans (bound 0 (by simpa using pos))

theorem root_norm (z : ℂ) (hp : 1 ≤ orderOf z) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one z) (by omega)

theorem root_ratio_norm (h : 1 ≤ orderOf z) (g : 1 ≤ orderOf w) : ‖w/z‖ = 1 := by
  rw [norm_div,root_norm _ h,root_norm _ g,div_one]

theorem incomplete_period {r : ℂ} (nr : r ≠ 1) {m : ℕ} (mp : 0 < m) (eq : r^m = 1) (N : ℕ) :
    ‖∑ j ∈ range N, r^j‖ ≤ (m:ℝ) := by
  have periodic : r^N = r^(N%m) := by
    conv_lhs => rw [← Nat.div_add_mod N m,pow_add,pow_mul,eq,one_pow,one_mul]
  have u := Complex.norm_eq_one_of_pow_eq_one eq mp.ne'
  rw [geom_sum_eq nr,periodic,← geom_sum_eq nr]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_pow,u,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (Nat.mod_lt N mp).le

theorem cross_period (lo : 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2)
    (hi : 1 ≤ orderOf w ∧ orderOf w ≤ 2*D^2) (ne : w ≠ z) (b N : ℕ) :
    ‖∑ j ∈ range N, (w/z)^(b+j)‖ ≤ 4*(D:ℝ)^4 := by
  have nz : z ≠ 0 := by
    have h := root_norm z lo.1
    rintro rfl
    simp at h
  have nr : w/z ≠ 1 := mt (div_eq_one_iff_eq nz).mp ne
  have hp : 0 < orderOf w * orderOf z := Nat.mul_pos hi.1 lo.1
  have eq : (w/z)^(orderOf w * orderOf z) = 1 := by
    rw [div_pow,pow_mul,pow_orderOf_eq_one,mul_comm,pow_mul,pow_orderOf_eq_one]
    simp
  simp_rw [pow_add]
  rw [← mul_sum,norm_mul,norm_pow,root_ratio_norm lo.1 hi.1,one_pow,one_mul]
  apply (incomplete_period nr hp eq N).trans
  have bound := Nat.mul_le_mul hi.2 lo.2
  exact_mod_cast bound.trans (le_of_eq (by ring) : 2*D^2 * (2*D^2) ≤ 4*D^4)

end BabaiDiameter.LogLog.Cyclo
