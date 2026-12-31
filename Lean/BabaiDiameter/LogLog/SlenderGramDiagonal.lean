import BabaiDiameter.LogLog.SlenderGramTail

/-! The diagonal weights of a projection and the supported state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {I : Type} [Fintype I] [DecidableEq I] {P H ρ : Matrix I I ℂ}

def p (P : Matrix I I ℂ) (i : I) : ℝ := (P i i).re

def s (P : Matrix I I ℂ) (i : I) : ℂ := (√(p P i) : ℂ)

omit [Fintype I] [DecidableEq I] in
theorem diag_real (pp : P.PosSemidef) (i : I) : P i i = (p P i:ℂ) := by
  have h := (Complex.nonneg_iff.mp (pp.diag_nonneg (i := i))).2
  exact Complex.ext rfl h.symm

omit [Fintype I] [DecidableEq I] in
theorem pn (pp : P.PosSemidef) (i : I) : 0 ≤ p P i :=
  (Complex.nonneg_iff.mp (pp.diag_nonneg (i := i))).1

omit [DecidableEq I] in
theorem sum_p (P : Matrix I I ℂ) : ∑ i, p P i = P.trace.re := by
  simp only [trace,Complex.re_sum,diag_apply,p]

omit [Fintype I] [DecidableEq I] in
theorem s_mul (pp : P.PosSemidef) (i : I) : s P i * s P i = P i i := by
  rw [s,←Complex.ofReal_mul,Real.mul_self_sqrt (pn pp i),←diag_real pp]

omit [Fintype I] [DecidableEq I] in
theorem norm_s (P : Matrix I I ℂ) (i : I) : ‖s P i‖ = √(p P i) := by
  rw [s,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

omit [Fintype I] [DecidableEq I] in
theorem zero_s (pp : P.PosSemidef) (i : I) (h : s P i = 0) : p P i = 0 := by
  rw [←Real.sq_sqrt (pn pp i),←norm_s,h,norm_zero]
  norm_num

omit [DecidableEq I] in
theorem row_norm (hp : IsStarProjection P) (i : I) : ∑ j, ‖P i j‖^2 = p P i := by
  have e : P*Pᴴ = P := by rw [hp.conjTranspose_eq,hp.mul_self]
  have a := congrArg Complex.re (congrFun₂ e i i)
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at a
  exact a

omit [DecidableEq I] in
theorem zero_row (hp : IsStarProjection P) (i j : I) (h : s P i = 0) : P i j = 0 := by
  have a := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖P i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [row_norm hp,zero_s hp.posSemidef i h] at a
  exact norm_eq_zero.mp (by nlinarith only [a])

theorem domination (hp : IsStarProjection P) (st : Quantum.State ρ) (supp : P*ρ=ρ)
    (i : I) : p ρ i ≤ ρ.opNorm*p P i := by
  have right : ρ*P = ρ := by
    have h := congrArg Matrix.conjTranspose supp
    rwa [conjTranspose_mul,st.1.isHermitian.eq,hp.conjTranspose_eq] at h
  have t := (Matrix.le_iff.mp st.1.isHermitian.le_opNorm_smul_one).mul_mul_conjTranspose_same P
  rw [hp.conjTranspose_eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,hp.mul_self,supp,right] at t
  have j := (Complex.nonneg_iff.mp (t.diag_nonneg (i := i))).1
  rw [Matrix.sub_apply,Matrix.smul_apply,Complex.sub_re,Complex.smul_re,smul_eq_mul] at j
  exact sub_nonneg.mp j

end Slender

end BabaiDiameter.LogLog.Packing
