import BabaiDiameter.LogLog.QuantumBandCross

/-! In the eigenbasis, both commutators have the same unitary weights.
The row and column sums bound the contribution of the exceptional strip. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Band

variable {ι : Type} [Fintype ι] {d L K : ℝ}

variable [DecidableEq ι] {A V U : Matrix ι ι ℂ} {a : ι → ℝ}

theorem comm_formula (da : A.IsDiagonalization V a) (U : Matrix ι ι ℂ) :
    (A*U-U*A).frobeniusNorm^2 = ∑ i, ∑ j, (a i-a j)^2 * ‖(Vᴴ*U*V) i j‖^2 := by
  have h : Vᴴᴴ*Vᴴ = 1 := by rw [conjTranspose_conjTranspose,da.mul_conjTranspose_self]
  rw [← frobeniusNorm_isometry_conj h,conjTranspose_conjTranspose,
    Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Vᴴ A,da.conjTranspose_mul_eq,
    Matrix.mul_assoc (_ * _) U V,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ U V,
    ← Matrix.mul_assoc Vᴴ U A,Matrix.mul_assoc _ A V,da.mul_eq,← Matrix.mul_assoc _ V,
    frobeniusNorm_sq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
  let Z := Vᴴ*U*V
  change ‖(a i:ℂ)*Z i j-Z i j*(a j:ℂ)‖^2 = _
  rw [mul_comm (Z i j),← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]

theorem unitary_column (hu : U ∈ unitaryGroup ι ℂ) (j : ι) : ∑ i, ‖U i j‖^2 = 1 := by
  have h : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  have c : ((Uᴴ*U) j j).re = 1 := by rw [h,one_apply_eq,Complex.one_re]
  rw [Matrix.mul_apply,Complex.re_sum] at c
  refine Eq.trans (sum_congr rfl fun i _ => ?_) c
  rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem unitary_row (hu : U ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖U i j‖^2 = 1 := by
  have h : Uᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem hu
  simpa only [conjTranspose_apply,norm_star] using unitary_column h i

theorem charge_total (hu : U ∈ unitaryGroup ι ℂ) (f : ι → ℝ) :
    (∑ i, ∑ j, (f i + f j)*‖U i j‖^2) = 2*∑ i, f i := by
  have col : (∑ i, ∑ j, f j*‖U i j‖^2) = ∑ j, f j := by
    rw [sum_comm]
    simp only [← Finset.mul_sum,unitary_column hu,mul_one]
  simp only [add_mul,sum_add_distrib,col,← Finset.mul_sum,unitary_row hu,mul_one,two_mul]

theorem comm_bound (da : A.IsDiagonalization V a) (ha : A.PosSemidef)
    {v m θ : ℝ} (vp : 0 < v) (mp : 0 < m) (lo : √v/2 ≤ θ)
    (hu : U ∈ unitaryGroup ι ℂ) :
    v/4*(cfc (cut θ) A*U-U*cfc (cut θ) A).frobeniusNorm^2 ≤
      2*(∑ i, charge θ (√v/(4*m)) (a i)) +
      16*m^2*(CFC.sqrt A*U-U*CFC.sqrt A).frobeniusNorm^2 := by
  have hv : V ∈ unitaryGroup ι ℂ := mem_unitaryGroup_iff'.mpr da.conjTranspose_mul_self
  have hv' : Vᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem hv
  have hz : Vᴴ*U*V ∈ unitaryGroup ι ℂ :=
    (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem hv' hu) hv
  have eq : CFC.sqrt A = cfc Real.sqrt A := ha.sqrt_eq_cfc
  have nn := da.posSemidef_iff.mp ha
  rw [eq,comm_formula (da.cfc (cut θ)),comm_formula (da.cfc Real.sqrt),
    ← charge_total hz (fun i => charge θ (√v/(4*m)) (a i))]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have t := mul_le_mul_of_nonneg_right (cross vp mp lo (nn i) (nn j))
    (sq_nonneg (‖(Vᴴ*U*V) i j‖))
  simpa only [add_mul,mul_assoc] using t

end Band
end BabaiDiameter.LogLog.Quantum
