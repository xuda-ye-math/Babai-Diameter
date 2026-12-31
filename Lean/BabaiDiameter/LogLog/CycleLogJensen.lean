import BabaiDiameter.LogLog.CycleLogUnitary

/-! Scalar logarithmic Jensen on each column of an isometry, then
summation in an eigenbasis of the compressed matrix. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C B V : Matrix I I ℂ} {P X : Matrix I J ℂ} {W : Matrix J J ℂ}
  {y : I → ℝ} {lo hi : ℝ}

omit [DecidableEq I] [Fintype J] in
theorem column (iso : Xᴴ*X = 1) (j : J) : ∑ i, Complex.normSq (X i j) = 1 := by
  have h : ((Xᴴ*X) j j).re = 1 := by rw [iso,one_apply_eq,Complex.one_re]
  rw [Matrix.mul_apply,Complex.re_sum] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]

omit [DecidableEq J] in
theorem weights (dc : C.IsDiagonalization V y) (P : Matrix I J ℂ)
    (W : Matrix J J ℂ) (j : J) :
    ((Wᴴ*(Pᴴ*C*P)*W) j j).re =
      ∑ i, Complex.normSq ((Vᴴ*P*W) i j)*y i := by
  let X := Vᴴ*P*W
  have h : Wᴴ*(Pᴴ*C*P)*W = Xᴴ*diagonal (fun i => (y i:ℂ))*X := by
    unfold X
    rw [dc.eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rfl
  rw [h,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,
    mul_comm ((starRingEnd ℂ) _),Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

omit [DecidableEq I] in
theorem log_mean (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (yp : ∀ i, 0 < y i) {t : ℝ} (tp : 0 < t) (avg : ∑ i, w i*y i = t) :
    ∑ i, w i*log (y i) ≤ log t := by
  have h (i : I) : w i*log (y i)-w i*log t ≤ w i*y i/t-w i := by
    have a := log_le_sub_one_of_pos (div_pos (yp i) tp)
    rw [log_div (yp i).ne' tp.ne'] at a
    have b := mul_le_mul_of_nonneg_left a (nn i)
    rw [mul_sub,mul_sub,← mul_div_assoc,mul_one] at b
    exact b
  have b := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.sum_mul,← sum_div,total,avg,div_self tp.ne',
    one_mul,sub_self] at b
  exact sub_nonpos.mp b

theorem compressed (dc : C.IsDiagonalization V y)
    (db : B.IsDiagonalization V (fun i => log (y i)))
    (lp : 0 < lo) (low : ∀ i, lo ≤ y i) (high : ∀ i, y i ≤ hi)
    (iso : Pᴴ*P = 1) :
    lo • (1:Matrix J J ℂ) ≤ Pᴴ*C*P ∧ Pᴴ*C*P ≤ hi • (1:Matrix J J ℂ) ∧
    (trace (Pᴴ*B*P)).re ≤ log (det (Pᴴ*C*P)).re := by
  let D := Pᴴ*C*P
  have hd : D.IsHermitian := isHermitian_conjTranspose_mul_mul P dc.isHermitian
  let W := hd.eigenvectors
  let t := hd.eigenvalues
  have dd : D.IsDiagonalization W t := hd.isDiagonalization
  let X := Vᴴ*P*W
  have isX : Xᴴ*X = 1 := by
    unfold X
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc V Vᴴ,dc.mul_conjTranspose_self,
      Matrix.one_mul,← Matrix.mul_assoc Pᴴ P,iso,dd.conjTranspose_mul_self]
  let w (j : J) (i : I) := Complex.normSq (X i j)
  have nn (j : J) (i : I) : 0 ≤ w j i := Complex.normSq_nonneg _
  have total (j : J) : ∑ i, w j i = 1 := column isX j
  have avg (j : J) : ∑ i, w j i*y i = t j := by
    have e := (weights dc P W j).symm
    change _ = ((Wᴴ*D*W) j j).re at e
    rw [dd.conj_eq,diagonal_apply_eq] at e
    exact e
  have lt (j : J) : lo ≤ t j := by
    have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (low i) (nn j i))
    rwa [← Finset.sum_mul,total,one_mul,avg] at h
  have ht (j : J) : t j ≤ hi := by
    have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (high i) (nn j i))
    rwa [← Finset.sum_mul,total,one_mul,avg] at h
  have tp (j : J) := lt_of_lt_of_le lp (lt j)
  refine ⟨dd.smul_one_le_iff.mpr lt,dd.le_smul_one_iff.mpr ht,?_⟩
  have tr : trace (Pᴴ*B*P) = trace (Wᴴ*(Pᴴ*B*P)*W) := by
    rw [trace_mul_cycle Wᴴ,dd.mul_conjTranspose_self,Matrix.one_mul]
  change (trace (Pᴴ*B*P)).re ≤ log D.det.re
  have detEq : D.det = ((∏ j, t j:ℝ):ℂ) := by rw [dd.det_eq,Complex.ofReal_prod]; rfl
  rw [tr,detEq,Complex.ofReal_re,log_prod (fun j _ => (tp j).ne'),trace,Complex.re_sum]
  refine sum_le_sum fun j _ => ?_
  rw [diag_apply,weights db]
  exact log_mean _ (nn j) (total j) (fun i => lt_of_lt_of_le lp (low i)) (tp j) (avg j)

end Cycle
end BabaiDiameter.LogLog.Quantum
