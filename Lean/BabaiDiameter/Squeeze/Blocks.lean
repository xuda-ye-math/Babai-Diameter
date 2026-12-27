import BabaiDiameter.Balance.Rotate
import BabaiDiameter.Spectral.Cut

/-! Recover weighted movement from a compressed operator norm estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Squeeze
open Matrix HS Balance
variable {I : Type*} [Fintype I] [DecidableEq I] {A D P B : Matrix I I ℂ} {e : ℝ}

theorem proj_bound (p : IsStarProjection P) : P.opNorm ≤ 1 := by
  obtain ⟨W,hW,eq⟩ := p.exists_isometry
  rw [← eq]
  have a := opNorm_le_one_of_isometry hW
  exact opNorm_mul_le_one a (by rw [opNorm_conjTranspose]; exact a)

theorem block_error (p : IsStarProjection P) (h : A ∈ unitaryGroup I ℂ)
    (tail : (B-P*B).frobeniusNorm ≤ e) (commute : (A*B-B*A).frobeniusNorm ≤ e) :
    (A*B-P*A*P*B).frobeniusNorm ≤ 4*e := by
  have sub : (B*A-P*B*A).frobeniusNorm ≤ e := by
    rw [← Matrix.sub_mul,right h]
    exact tail
  have first := frobeniusNorm_sub_le_add_sub (A*B) (B*A) (P*B*A)
  have middle : (P*B*A-P*A*B).frobeniusNorm ≤ e := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc P A,← Matrix.mul_sub]
    apply (contract (proj_bound p) _).trans
    rwa [frobeniusNorm_sub_comm]
  have last : (P*A*B-P*A*P*B).frobeniusNorm ≤ e := by
    rw [Matrix.mul_assoc (P*A) P B,← Matrix.mul_sub]
    exact (contract (opNorm_mul_le_one (proj_bound p) (opNorm_le_one_of_unitary h)) _).trans tail
  apply (frobeniusNorm_sub_le_add_sub _ (P*B*A) _).trans
  have mid := frobeniusNorm_sub_le_add_sub (P*B*A) (P*A*B) (P*A*P*B)
  linarith only [first,mid,sub,middle,last,commute]

theorem compare (p : IsStarProjection P) (h : A ∈ unitaryGroup I ℂ)
    (u : D ∈ unitaryGroup I ℂ) (tail : (B-P*B).frobeniusNorm ≤ e)
    (ca : (A*B-B*A).frobeniusNorm ≤ e) (cd : (D*B-B*D).frobeniusNorm ≤ e)
    (near : (P*A*P-P*D*P).opNorm ≤ 1/10^50) :
    (A*B-D*B).frobeniusNorm ≤ 8*e + 1/10^50*B.frobeniusNorm := by
  have l := block_error p h tail ca
  have r := block_error p u tail cd
  rw [frobeniusNorm_sub_comm] at r
  have mid := (frobeniusNorm_mul_le_opNorm_mul (P*A*P-P*D*P) B).trans
    (mul_le_mul_of_nonneg_right near (frobeniusNorm_nonneg B))
  rw [Matrix.sub_mul] at mid
  apply (frobeniusNorm_sub_le_add_sub _ (P*A*P*B) _).trans
  linarith only [l,r,mid,frobeniusNorm_sub_le_add_sub (P*A*P*B) (P*D*P*B) (D*B)]

end BabaiDiameter.Squeeze
