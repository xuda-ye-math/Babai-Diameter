import BabaiDiameter.LogLog.QuantumChainCount
import BabaiDiameter.LogLog.QuantumSupplyOrdered

/-! The double commutator with a positive square root is bounded by the
commutator with its square. Measuring the sum of the two effects this
way suffices even at zero eigenvalues. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I : Type} [Fintype I] [DecidableEq I] {K U : Matrix I I ℂ} {a : I → ℝ}

omit [DecidableEq I] in
def bracket (K T : Matrix I I ℂ) := K*T - T*K

theorem entry (d : K.IsDiagonalization U a) (T : Matrix I I ℂ) (i j : I) :
    (Uᴴ * bracket K T * U) i j = ((a i - a j : ℝ):ℂ) * (Uᴴ * T * U) i j := by
  rw [bracket,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Uᴴ K,d.conjTranspose_mul_eq,
    Matrix.mul_assoc _ Uᴴ T,Matrix.mul_assoc _ (Uᴴ * T) U,
    ← Matrix.mul_assoc Uᴴ T K,Matrix.mul_assoc (Uᴴ*T) K U,d.mul_eq,
    ← Matrix.mul_assoc (Uᴴ*T) U,
    Matrix.sub_apply,diagonal_mul,mul_diagonal]
  change (a i:ℂ) * (Uᴴ * T * U) i j - (Uᴴ * T * U) i j * (a j:ℂ) = _
  rw [Complex.ofReal_sub,sub_mul,mul_comm (a j:ℂ)]

private theorem scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x-y| * |x-y| ≤ |x*x - y*y| := by
  have h : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show x*x-y*y = (x-y)*(x+y) by ring,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem entry_bound (d : K.IsDiagonalization U a) (p : K.PosSemidef)
    (T : Matrix I I ℂ) (i j : I) :
    ‖(Uᴴ * bracket K (bracket K T) * U) i j‖ ≤ ‖(Uᴴ * bracket (K*K) T * U) i j‖ := by
  have pos := d.posSemidef_iff.mp p
  rw [entry d,entry d,entry (d.mul d),← mul_assoc,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (scalar (pos i) (pos j)) (norm_nonneg _)

theorem double_bound (p : K.PosSemidef) (T : Matrix I I ℂ) :
    (bracket K (bracket K T)).opNorm ≤ (Fintype.card I:ℝ) * (bracket (K*K) T).opNorm := by
  have d := p.isHermitian.isDiagonalization
  let U := p.isHermitian.eigenvectors
  have u : U ∈ unitaryGroup I ℂ := d.1
  have eq (B : Matrix I I ℂ) : (Uᴴ * B * U).opNorm = B.opNorm := by
    rw [opNorm_mul_unitary _ u,opNorm_unitary_mul (show Uᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem u)]
  have h (i j : I) :
      ‖(Uᴴ * bracket K (bracket K T) * U) i j‖ ≤ (bracket (K*K) T).opNorm :=
    (entry_bound d p _ i j).trans ((norm_apply_le_opNorm _ _ _).trans_eq (eq _))
  rw [← eq (bracket K (bracket K T))]
  apply (opNorm_le_frobeniusNorm _).trans
  have b := frobeniusNorm_le_of_norm_apply_le (opNorm_nonneg _) h
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg _)] at b

end Sequential
end BabaiDiameter.LogLog.Quantum
