import BabaiDiameter.LogLog.QuantumMaps

/-! Reading a state in an arbitrary orthonormal basis. The diagonal is a
probability vector, and this operation cannot decrease spectral entropy. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B U : Matrix ι ι ℂ} {a : ι → ℝ}

def observed (U A : Matrix ι ι ℂ) (i : ι) : ℝ := ((Uᴴ * A * U) i i).re

theorem observed_eq (da : A.IsDiagonalization U a) (i : ι) : observed U A i = a i := by
  rw [observed,da.conjTranspose_mul_eq,Matrix.mul_assoc,da.conjTranspose_mul_self,Matrix.mul_one,
    diagonal_apply_eq]
  exact Complex.ofReal_re _

theorem observed_sum (da : A.IsDiagonalization U a) (hb : State B) : ∑ i, observed U B i = 1 := by
  unfold observed
  rw [← Complex.re_sum]
  change (trace (Uᴴ * B * U)).re = 1
  rw [trace_mul_cycle,da.mul_conjTranspose_self,Matrix.one_mul,hb.re]

theorem observed_bounds (da : A.IsDiagonalization U a) (hb : State B)
    {M : ℝ} (h : (M • (1:Matrix ι ι ℂ)-B).PosSemidef) (i : ι) :
    0 ≤ observed U B i ∧ observed U B i ≤ M := by
  have p : 0 ≤ (Uᴴ * B * U) i i := (hb.1.conjTranspose_mul_mul_same U).diag_nonneg
  have q : 0 ≤ (Uᴴ * (M • (1:Matrix ι ι ℂ)-B) * U) i i :=
    (h.conjTranspose_mul_mul_same U).diag_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    da.conjTranspose_mul_self,Matrix.sub_apply,Matrix.smul_apply,one_apply_eq] at q
  have le := (Complex.nonneg_iff.mp q).1
  rw [Complex.sub_re,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one] at le
  exact ⟨(Complex.nonneg_iff.mp p).1,sub_nonneg.mp le⟩

theorem observed_distance (da : A.IsDiagonalization U a) (B C : Matrix ι ι ℂ) :
    ∑ i, |observed U B i - observed U C i| ≤ (B-C).traceNorm := by
  let K (i : ι) : Matrix ι ι ℂ := single i i (1:ℂ) * Uᴴ
  have kk : ∑ i, (K i)ᴴ * K i = 1 := by
    have row (i : ι) : (K i)ᴴ * K i = U * single i i (1:ℂ) * Uᴴ := by
      unfold K
      rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_single,star_one,Matrix.mul_assoc,
        ← Matrix.mul_assoc (single i i (1:ℂ)),single_mul_single_same,one_mul,Matrix.mul_assoc]
    simp_rw [row]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,sum_single_one,Matrix.mul_one,da.mul_conjTranspose_self]
  have coord (X : Matrix ι ι ℂ) : channel K X = diagonal (fun i => (Uᴴ * X * U) i i) := by
    rw [channel,← sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold K
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_single,star_one,← Matrix.mul_assoc,
      Matrix.mul_assoc (single i i (1:ℂ)),Matrix.mul_assoc (single i i (1:ℂ)),single_mul_mul_single,
      one_mul,mul_one]
  have d := channel_distance K kk B C
  rw [coord,coord,diagonal_sub,traceNorm_diagonal] at d
  apply le_trans _ d
  refine Finset.sum_le_sum fun i _ => ?_
  rw [observed,observed,← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private theorem squares_col {W : Matrix ι ι ℂ} (h : Wᴴ * W = 1) (i : ι) :
    ∑ j, Complex.normSq (W j i) = 1 := by
  have c : ((Wᴴ * W) i i).re = 1 := by rw [h,one_apply_eq,Complex.one_re]
  rw [Matrix.mul_apply,Complex.re_sum] at c
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) c
  rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]

private theorem weighted_diag (W : Matrix ι ι ℂ) (b : ι → ℝ) (i : ι) :
    ((Wᴴ * diagonal (fun j => (b j:ℂ)) * W) i i).re =
      ∑ j, Complex.normSq (W j i) * b j := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,mul_comm ((starRingEnd ℂ) _),
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

theorem entropy_le_observed (da : A.IsDiagonalization U a) (hb : State B) :
    entropy B ≤ ∑ i, negMulLog (observed U B i) := by
  let V := hb.1.isHermitian.eigenvectors
  let b := hb.1.isHermitian.eigenvalues
  let W := Vᴴ * U
  have db : B.IsDiagonalization V b := hb.1.isHermitian.isDiagonalization
  have col : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc V,db.mul_conjTranspose_self,Matrix.one_mul,da.conjTranspose_mul_self]
  have row : W * Wᴴ = 1 := by
    unfold W
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U,da.mul_conjTranspose_self,Matrix.one_mul,db.conjTranspose_mul_self]
  have obs (i : ι) : observed U B i = ∑ j, Complex.normSq (W j i) * b j := by
    rw [← weighted_diag W b i, observed,db.eq]
    unfold W
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rfl
  have one (j : ι) : ∑ i, Complex.normSq (W j i) = 1 := by
    have t := squares_col (W:=Wᴴ) (by rw [conjTranspose_conjTranspose,row]) j
    simpa only [conjTranspose_apply,Complex.star_def,Complex.normSq_conj] using t
  rw [entropy_eq_sum db]
  calc
    _ = ∑ j, ∑ i, Complex.normSq (W j i) * negMulLog (b j) := by
      simp only [← Finset.sum_mul,one,one_mul]
    _ = ∑ i, ∑ j, Complex.normSq (W j i) * negMulLog (b j) := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [obs]
      exact concaveOn_negMulLog.le_map_sum (fun j _ => Complex.normSq_nonneg (W j i))
        (squares_col col i) (fun j _ => db.posSemidef_iff.mp hb.1 j)

end BabaiDiameter.LogLog.Quantum
