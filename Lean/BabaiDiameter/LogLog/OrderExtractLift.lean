import BabaiDiameter.LogLog.OrderExtractSmooth
import BabaiDiameter.LogLog.QuantumCopies

/-! Direct sums of representations and the state of a normalized projection. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Extract

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]

def liftRep (U : G →* Matrix I I ℂ) (N : ℕ) :
    G →* Matrix (I × Fin N) (I × Fin N) ℂ where
  toFun g := Quantum.Replicas.liftMat N (U g)
  map_one' := by rw [map_one,Quantum.Replicas.liftMat,one_kronecker_one]
  map_mul' a b := by
    simp only [map_mul,Quantum.Replicas.liftMat,←mul_kronecker_mul,Matrix.one_mul]

def normalized (P : Matrix I I ℂ) : Matrix I I ℂ := (P.rank:ℝ)⁻¹ • P

theorem state {P : Matrix I I ℂ} (hp : IsStarProjection P) (pr : 1 ≤ P.rank) :
    Quantum.State (normalized P) := by
  refine ⟨Matrix.nonneg_iff_posSemidef.mp (smul_nonneg (by positivity) hp.nonneg),?_⟩
  rw [normalized,trace_smul,hp.trace_eq_rank,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,inv_mul_cancel₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mp pr)]

omit [DecidableEq I] in
theorem normalized_trace (P X : Matrix I I ℂ) :
    trace (normalized P * X) = (P.rank:ℂ)⁻¹ * trace (P*X) := by
  rw [normalized,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem state_dom {P : Matrix I I ℂ} (hp : IsStarProjection P) (pr : 1 ≤ P.rank)
    {K : ℝ} (big : 10^30 ≤ K) : P ≤ (K^3*(P.rank:ℝ)) • normalized P := by
  have r : 0 < (P.rank:ℝ) := Nat.cast_pos.mpr pr
  rw [normalized,smul_smul,mul_assoc,mul_inv_cancel₀ r.ne',mul_one]
  exact le_smul_of_one_le_left hp.nonneg (one_le_pow₀ (k1 big))

end Extract
end BabaiDiameter.LogLog.Orders
