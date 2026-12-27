import Mathlib.Analysis.Matrix.Spectrum
import Shared.LinearAlgebra.TraceNorm

set_option autoImplicit false

/-! The complex Gram inequality underlying the final obstruction. -/

namespace BabaiDiameter
open Matrix Finset
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem gram_energy {A : Matrix I I ℂ} (h : A.IsHermitian) :
    (A * A).trace.re = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← h.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private theorem trace_lower {A : Matrix I I ℂ} (h : A.IsHermitian) :
    ‖A.trace‖^2 ≤ (Fintype.card I : ℝ) * (A * A).trace.re := by
  rw [gram_energy h]
  have tri : ‖A.trace‖ ≤ ∑ i, ‖A i i‖ := norm_sum_le univ (fun i => A i i)
  apply (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖A i i‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  apply cs.trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  exact single_le_sum (f := fun j => ‖A i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

private theorem trace_upper {A : Matrix I I ℂ} (h : A.IsHermitian)
    (diag : ∀ i, A i i = 1) {t : ℝ} (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ t) :
    (A * A).trace.re ≤ (Fintype.card I : ℝ) * (1 + Fintype.card I * t^2) := by
  classical
  rw [gram_energy h]
  have row (i : I) : (∑ j, ‖A i j‖^2) ≤ 1 + Fintype.card I * t^2 := by
    calc
      _ ≤ ∑ j, ((if i = j then (1:ℝ) else 0) + t^2) := by
        refine sum_le_sum fun j _ => ?_
        split
        · next eq => rw [← eq, diag, norm_one, one_pow]; exact le_add_of_nonneg_right (sq_nonneg _)
        · next ne => rw [zero_add]; exact pow_le_pow_left₀ (norm_nonneg _) (off i j ne) 2
      _ = _ := by simp [sum_add_distrib]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => row i)

theorem gram_floor [Nonempty I] [Nonempty J] (V : Matrix I J ℂ)
    (diag : ∀ i, (V * Vᴴ) i i = 1)
    {t : ℝ} (off : ∀ i j, i ≠ j → ‖(V * Vᴴ) i j‖ ≤ t) :
    1 / (Fintype.card J : ℝ) ≤ 1 / (Fintype.card I : ℝ) + t^2 := by
  have ht : (Vᴴ * V).trace = (Fintype.card I : ℂ) := by
    rw [Matrix.trace_mul_comm]
    simp [Matrix.trace, diag]
  have he : (Vᴴ * V * (Vᴴ * V)).trace = (V * Vᴴ * (V * Vᴴ)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ V]
    simp only [Matrix.mul_assoc]
  have low := trace_lower (isHermitian_conjTranspose_mul_self V)
  rw [ht, Complex.norm_natCast, he] at low
  have high := trace_upper (isHermitian_mul_conjTranspose_self V) diag off
  have bound := low.trans (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg _))
  have ni : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have nj : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  apply (mul_le_mul_iff_right₀ ni).mp
  linarith only [bound]

variable [Nonempty I] [Nonempty J] [DecidableEq J]

/-- In a d-dimensional local unitary model, the unit vectors come from matrices
with d² entries. The error below is measured in the operator norm. -/
theorem local_gram_floor (U : I → Matrix J J ℂ) (W : I → I → Matrix J J ℂ)
    (unit : ∀ i, (U i)ᴴ * U i = 1)
    (ρ : Matrix J J ℂ) (pos : ρ.PosSemidef) (tr : ρ.trace = 1)
    {t ε : ℝ} (coeff : ∀ i j, i ≠ j → ‖(ρ * W i j).trace‖ ≤ t)
    (approx : ∀ i j, i ≠ j → ((U i)ᴴ * U j - W i j).opNorm ≤ ε) :
    1 / (Fintype.card J : ℝ)^2 ≤ 1 / (Fintype.card I : ℝ) + (t + ε)^2 := by
  obtain ⟨X, hx⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp pos
  let V : Matrix I (J × J) ℂ := Matrix.of fun i p => star ((U i * Xᴴ) p.2 p.1)
  have entry (i j : I) : (V * Vᴴ) i j = (ρ * ((U i)ᴴ * U j)).trace := by
    calc
      _ = ((U i * Xᴴ)ᴴ * (U j * Xᴴ)).trace := by
        simp only [V, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
          Matrix.conjTranspose_apply, star_star, Matrix.trace, Matrix.diag_apply]
      _ = (X * ((U i)ᴴ * U j) * Xᴴ).trace := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle, hx]
  have diag (i : I) : (V * Vᴴ) i i = 1 := by rw [entry, unit, Matrix.mul_one, tr]
  have off (i j : I) (ne : i ≠ j) : ‖(V * Vᴴ) i j‖ ≤ t + ε := by
    rw [entry]
    apply (norm_le_norm_add_norm_sub (ρ * W i j).trace _).trans
    apply add_le_add (coeff i j ne)
    rw [norm_sub_rev, ← Matrix.trace_sub, ← Matrix.mul_sub, Matrix.trace_mul_comm]
    apply (Matrix.norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans
    rw [pos.traceNorm_eq, tr, RCLike.one_re, mul_one]
    exact approx i j ne
  simpa only [Fintype.card_prod, Nat.cast_mul, sq] using gram_floor V diag off

/-- Numerical final step of Theorem 1. The first argument counts the elements
in the test set. The second counts the rows of the model matrices. -/
theorem gram_contradiction {X n d t ε : ℝ} (large : 3 ≤ X) (many : X^8 ≤ n)
    (pos : 0 < d) (small : d ≤ X^3) (nn : 0 ≤ t + ε)
    (trace : t ≤ 1 / X^4) (err : ε ≤ 1 / X^4)
    (floor : 1 / d^2 ≤ 1 / n + (t + ε)^2) : False := by
  have xp : 0 < X := by linarith
  have h : 1 / (X^3)^2 ≤ 1 / X^8 + (1 / X^4 + 1 / X^4)^2 :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pos.le small 2)).trans
      (floor.trans (add_le_add (one_div_le_one_div_of_le (by positivity) many)
        (pow_le_pow_left₀ nn (add_le_add trace err) 2)))
  field_simp at h
  nlinarith

end BabaiDiameter
