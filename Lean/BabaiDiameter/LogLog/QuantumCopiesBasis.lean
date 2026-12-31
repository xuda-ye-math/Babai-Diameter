import BabaiDiameter.LogLog.QuantumCopiesWeights

/-! The projection in the copied eigenbasis. Each eigenvector is kept
in an initial segment of the copies. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Replicas

variable {ι : Type} [Fintype ι] {N d : ℕ}

variable [DecidableEq ι] {A V X : Matrix ι ι ℂ} {a : ι → ℝ}

abbrev liftMat (N : ℕ) (U : Matrix ι ι ℂ) :=
  U ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)

theorem lift_unitary (hv : V ∈ unitaryGroup ι ℂ) :
    liftMat N V ∈ unitaryGroup (ι × Fin N) ℂ := by
  have eq : Vᴴ*V = 1 := mem_unitaryGroup_iff'.mp hv
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose,liftMat,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,eq,Matrix.one_mul,one_kronecker_one]

omit [DecidableEq ι] in
theorem lift_conj (N : ℕ) (V X : Matrix ι ι ℂ) :
    (liftMat N V)ᴴ*liftMat N X*liftMat N V = liftMat N (Vᴴ*X*V) := by
  unfold liftMat
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]

theorem coord_trace (da : A.IsDiagonalization V a) (U : Matrix ι ι ℂ) :
    trace (A*U) = ∑ i, (a i:ℂ)*(Vᴴ*U*V) i i := by
  let D := diagonal (fun i => (a i:ℂ))
  have eq : A = V*D*Vᴴ := da.eq
  rw [eq,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm V,Matrix.mul_assoc,trace]
  exact sum_congr rfl fun i _ => diagonal_mul _ _ _ _

variable {b : ι → ℕ} {P : Matrix (ι × Fin N) (ι × Fin N) ℂ}

def entries (N : ℕ) (b : ι → ℕ) (z : ι × Fin N) : ℝ := bit (b z.1) z.2

theorem build (hv : V ∈ unitaryGroup ι ℂ) (cap : ∀ i, b i ≤ N) :
    ∃ P : Matrix (ι × Fin N) (ι × Fin N) ℂ, IsStarProjection P ∧
    P.IsDiagonalization (liftMat N V) (entries N b) ∧ ∑ i, b i = P.rank := by
  let W := liftMat N V
  let P := W*diagonal (fun z => (entries N b z:ℂ))*Wᴴ
  have pd : P.IsDiagonalization W (entries N b) := ⟨lift_unitary hv,rfl⟩
  have proj : IsStarProjection P := by
    apply pd.isProjection_iff.mpr
    intro z
    unfold entries bit
    split <;> simp
  refine ⟨P,proj,pd,?_⟩
  have tr := pd.re_trace_eq
  rw [RCLike.re_to_complex,proj.trace_eq_rank,Complex.natCast_re,Fintype.sum_prod_type] at tr
  simp only [entries,bit_sum (cap _)] at tr
  exact_mod_cast tr.symm

theorem lifted_trace (pd : P.IsDiagonalization (liftMat N V) (entries N b))
    (cap : ∀ i, b i ≤ N) (U : Matrix ι ι ℂ) :
    trace (P*liftMat N U) = ∑ i, (b i:ℂ)*(Vᴴ*U*V) i i := by
  rw [coord_trace pd,lift_conj,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [entries,liftMat,kronecker_apply,one_apply_eq,mul_one,
    ← Finset.sum_mul,← Complex.ofReal_sum,bit_sum (cap i),Complex.ofReal_natCast]

theorem diagonal_bound (hu : X ∈ unitaryGroup ι ℂ) (i : ι) : ‖X i i‖ ≤ 1 := by
  have h := single_le_sum (s:=univ) (f:=fun j => ‖X i j‖^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [Band.unitary_row hu] at h
  exact le_of_sq_le_sq (by simpa only [one_pow] using h) zero_le_one

theorem trace_difference (hu : X ∈ unitaryGroup ι ℂ) (a : ι → ℝ) (b : ι → ℕ)
    (r : ℕ) : ‖(r:ℂ)⁻¹*(∑ i, (b i:ℂ)*X i i) - ∑ i, (a i:ℂ)*X i i‖ ≤
      ∑ i, |(b i:ℝ)/r-a i| := by
  rw [Finset.mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,inv_mul_eq_div,← sub_mul,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (diagonal_bound hu i)

end Replicas
end BabaiDiameter.LogLog.Quantum
