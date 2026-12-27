import BabaiDiameter.Spectral.Rank

/-! A projection difference is a commutator up to a quadratic error.
Using the reflection in the projection keeps the coefficient equal to one. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℂ}

theorem reflection_bound (p : IsStarProjection P) :
    (1-P-P).opNorm ≤ 1 := by
  apply opNorm_le_one_of_isometry
  rw [conjTranspose_sub,conjTranspose_sub,conjTranspose_one,p.conjTranspose_eq]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,p.mul_self]
  abel

theorem projection_identity (p : IsStarProjection P) (q : IsStarProjection Q) :
    let L := Q-P
    let D := P*L-L*P
    L = P*D-D*P+(1-P-P)*(L*L) := by
  let L := Q-P
  have id : L*L = L-P*L-L*P := by
    unfold L
    simp only [Matrix.sub_mul,Matrix.mul_sub,p.mul_self,q.mul_self]
    abel
  change L = P*(P*L-L*P)-(P*L-L*P)*P+(1-P-P)*(L*L)
  rw [id]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_assoc,
    p.mul_self]
  rw [← Matrix.mul_assoc P P,p.mul_self]
  abel

omit [DecidableEq I] in
theorem comm_trace (P D U : Matrix I I ℂ) :
    ((P*D-D*P)*U).trace = (D*(U*P-P*U)).trace := by
  rw [Matrix.sub_mul,trace_sub,Matrix.mul_sub,trace_sub,Matrix.mul_assoc D,
    ← Matrix.mul_assoc D U,trace_mul_cycle D U P]

omit [DecidableEq I] in
theorem comm_frob_le (p : IsStarProjection P) (L : Matrix I I ℂ) :
    (P*L-L*P).frobeniusNorm ≤ 2 * L.frobeniusNorm := by
  have le := p.opNorm_le_one
  have l := (frobeniusNorm_mul_le_opNorm_mul P L).trans
    (mul_le_of_le_one_left (frobeniusNorm_nonneg _) le)
  have r := (frobeniusNorm_mul_le_mul_opNorm L P).trans
    (mul_le_of_le_one_right (frobeniusNorm_nonneg _) le)
  exact (frobeniusNorm_sub_le _ _).trans (by linarith only [l,r])

end BabaiDiameter
