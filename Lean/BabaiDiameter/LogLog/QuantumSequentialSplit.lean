import BabaiDiameter.LogLog.QuantumSequentialWeight

/-! The weighted entropy decreases at each step. Its decrease controls
the signed correlation after subtraction of the earlier state's test. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I : Type} [Fintype I] [DecidableEq I] {X Y Z T A : Matrix I I ℂ}

theorem signed_moment (p : X.PosSemidef) (q : Y.PosSemidef) (eq : X + Y = Z)
    (h : T.IsHermitian ∧ T.opNorm ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    2*t*(((X-Y)*T).trace.re - weight Z * ‖(normalized Z * T).trace‖) ≤
      2*(cost Z - (cost X + cost Y)) + t^2 * weight Z := by
  have a := moment p q eq h t
  have b := moment q p ((add_comm _ _).trans eq) h (-t)
  have w : weight Z = weight X + weight Y := by rw [← eq,weight_add]
  have sum : (X * cfc Real.log (normalized Z)).trace.re +
      (Y * cfc Real.log (normalized Z)).trace.re = -cost Z := by
    rw [← Complex.add_re,← trace_add,← Matrix.add_mul,eq,
      ← weighted_trace (eq ▸ p.add q : Z.PosSemidef),cost,entropy,mul_neg,neg_neg]
  have c := abs_le.mp (Complex.abs_re_le_norm (normalized Z * T).trace)
  have old : weight X * (normalized Z * T).trace.re - weight Y * (normalized Z * T).trace.re ≤
      weight Z * ‖(normalized Z * T).trace‖ := by
    rw [w]
    linarith only [mul_le_mul_of_nonneg_left c.2 (weight_nonneg p),
      mul_le_mul_of_nonneg_left c.1 (weight_nonneg q)]
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re]
  linarith only [a,b,sum,mul_le_mul_of_nonneg_left old ht,congrArg (fun u => t^2*u) w]

def gram (H : Matrix I I ℂ) := Hᴴ * H
def mass (H : Matrix I I ℂ) := weight (gram H)
def potential (H : Matrix I I ℂ) := cost (gram H)
def score (A T H : Matrix I I ℂ) := (A * (H*T*Hᴴ)).trace.re

omit [DecidableEq I] in
theorem gram_pos (H : Matrix I I ℂ) : (gram H).PosSemidef := posSemidef_conjTranspose_mul_self _

omit [DecidableEq I] in
theorem mass_nonneg (H : Matrix I I ℂ) : 0 ≤ mass H := weight_nonneg (gram_pos H)

theorem mass_one :
    mass (1 : Matrix I I ℂ) = (Fintype.card I:ℝ) := by
  rw [mass,gram,conjTranspose_one,Matrix.one_mul,weight,Matrix.trace_one,Complex.natCast_re]

variable (a : A.IsHermitian ∧ A.opNorm ≤ 1)
include a

theorem gram_add (H : Matrix I I ℂ) :
    gram (positive A * H) + gram (negative A * H) = gram H := by
  simp only [gram,conjTranspose_mul,pos_star,neg_star,Matrix.mul_assoc]
  rw [← Matrix.mul_add,← Matrix.mul_assoc (positive A),← Matrix.mul_assoc (negative A),
    ← Matrix.add_mul,sum_squares a,Matrix.one_mul]

theorem gram_sub (H : Matrix I I ℂ) :
    gram (positive A * H) - gram (negative A * H) = Hᴴ * A * H := by
  simp only [gram,conjTranspose_mul,pos_star,neg_star,Matrix.mul_assoc]
  rw [← Matrix.mul_sub,← Matrix.mul_assoc (positive A),← Matrix.mul_assoc (negative A),
    ← Matrix.sub_mul,diff_squares a]

theorem mass_add (H : Matrix I I ℂ) :
    mass (positive A * H) + mass (negative A * H) = mass H := by
  rw [mass,mass,← weight_add,gram_add a,mass]

theorem split (h : T.IsHermitian ∧ T.opNorm ≤ 1) (H : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    2*t*(score A T H - mass H * ‖(normalized (gram H) * T).trace‖) ≤
      2*(potential H - (potential (positive A*H) + potential (negative A*H))) + t^2 * mass H := by
  have b := signed_moment (gram_pos _) (gram_pos _) (gram_add a H) h ht
  rw [gram_sub a,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm Hᴴ] at b
  simp only [Matrix.mul_assoc] at b
  unfold score
  simp only [Matrix.mul_assoc]
  exact b

end Sequential
end BabaiDiameter.LogLog.Quantum
