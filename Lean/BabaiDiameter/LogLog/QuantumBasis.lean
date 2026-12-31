import BabaiDiameter.LogLog.QuantumChannel

/-! The two eigenbases are independent. In the mixed coordinates Vᴴ Y U
the two quadratic penalties are diagonal even for singular states. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B U V : Matrix ι ι ℂ} {a b : ι → ℝ}
    (da : A.IsDiagonalization U a) (db : B.IsDiagonalization V b)
include da db

theorem supported_entry (s : supported A B) (i j : ι) (hb : b j = 0) :
    a i = 0 ∨ (Vᴴ * U) j i = 0 := by
  have z : B *ᵥ V.col j = 0 := by
    funext k
    change (B * V) k j = 0
    rw [db.mul_eq, mul_diagonal,hb]
    simp
  have r : (Uᴴ * A * V) i j = 0 := by
    change ((Uᴴ * A) *ᵥ V.col j) i = 0
    rw [← mulVec_mulVec, s _ z, mulVec_zero, Pi.zero_apply]
  rw [da.conjTranspose_mul_eq, Matrix.mul_assoc,diagonal_mul] at r
  rcases mul_eq_zero.mp r with h|h
  · exact Or.inl (RCLike.ofReal_eq_zero.mp h)
  · right
    simpa only [← conjTranspose_apply,conjTranspose_mul,conjTranspose_conjTranspose,star_zero]
      using congrArg star h

theorem trace_pair (X Y : Matrix ι ι ℂ) :
    (trace (A * (Xᴴ * Y))).re = ∑ i, ∑ j, a i *
      (star ((Vᴴ * X * U) j i) * (Vᴴ * Y * U) j i).re := by
  have eq : (Vᴴ * X * U)ᴴ * (Vᴴ * Y * U) = Uᴴ * (Xᴴ * Y) * U := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V,db.mul_conjTranspose_self,Matrix.one_mul]
  have diag : trace (A * (Xᴴ * Y)) =
      trace (diagonal (fun i => (a i:ℂ)) * ((Vᴴ * X * U)ᴴ * (Vᴴ * Y * U))) := by
    rw [eq,da.eq,Matrix.mul_assoc U,Matrix.mul_assoc U,trace_mul_comm U]
    simp only [Matrix.mul_assoc]
    rfl
  rw [diag, trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,diagonal_mul,Matrix.mul_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.re_sum,Finset.mul_sum]
  simp only [conjTranspose_apply]

theorem trace_one (Y : Matrix ι ι ℂ) :
    (trace (A * Y)).re =
      ∑ i, ∑ j, a i * (star ((Vᴴ * U) j i) * (Vᴴ * Y * U) j i).re := by
  simpa only [conjTranspose_one, Matrix.one_mul,Matrix.mul_one] using
    trace_pair da db (1 : Matrix ι ι ℂ) Y

theorem trace_square (Y : Matrix ι ι ℂ) :
    (trace (A * (Yᴴ * Y))).re =
      ∑ i, ∑ j, a i * Complex.normSq ((Vᴴ * Y * U) j i) := by
  rw [trace_pair da db]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def,mul_comm ((starRingEnd ℂ) _),Complex.mul_conj,Complex.ofReal_re]

theorem trace_square' (Y : Matrix ι ι ℂ) :
    (trace (B * (Y * Yᴴ))).re =
      ∑ i, ∑ j, b j * Complex.normSq ((Vᴴ * Y * U) j i) := by
  have r := trace_square db da Yᴴ
  rw [conjTranspose_conjTranspose, Finset.sum_comm,
    show Uᴴ * Yᴴ * V = (Vᴴ * Y * U)ᴴ by
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]] at r
  simpa only [conjTranspose_apply,Complex.star_def,Complex.normSq_conj] using r

theorem trace_weights :
    (trace A).re = ∑ i, ∑ j, a i * Complex.normSq ((Vᴴ * U) j i) := by
  simpa only [conjTranspose_one, Matrix.one_mul,Matrix.mul_one] using
    trace_square da db (1 : Matrix ι ι ℂ)

theorem trace_rel :
    rel A B = ∑ i, ∑ j,
      a i * (Real.log (a i) - Real.log (b j)) * Complex.normSq ((Vᴴ * U) j i) := by
  unfold rel
  rw [trace_one da db,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc Vᴴ,
    (da.cfc Real.log).mul_eq,(db.cfc Real.log).conjTranspose_mul_eq,
    ← Matrix.mul_assoc Vᴴ,Matrix.mul_assoc _ Vᴴ U]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,mul_diagonal,diagonal_mul]
  change a i * (star ((Vᴴ * U) j i) * ((Vᴴ * U) j i * (Real.log (a i) : ℂ) -
    (Real.log (b j) : ℂ) * (Vᴴ * U) j i)).re = _
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

omit da db in
def weight (u a b : ℝ) : ℝ := (1-u)*b + u*a

omit da db in
def piece (u a b : ℝ) (c y : ℂ) : ℝ :=
  2 * a * (star c * y).re - weight u a b * Complex.normSq y

theorem test_expansion (u : ℝ) (Y : Matrix ι ι ℂ) :
    test u A B Y = ∑ i, ∑ j,
      piece u (a i) (b j) ((Vᴴ * U) j i) ((Vᴴ * Y * U) j i) := by
  unfold test
  rw [trace_one da db,trace_square' da db,trace_square da db]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold piece weight
  ring

end BabaiDiameter.LogLog.Quantum
