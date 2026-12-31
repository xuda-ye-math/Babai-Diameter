import BabaiDiameter.LogLog.CycleMatrixPowers

/-! Only the edges need leakage control. The covariance is expanded
into unitary powers on the other side of the trace pairing. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {A X : Matrix I I ℂ} {P : Matrix I J ℂ} {K : ℝ}

omit [DecidableEq I] in
theorem off_square (B C : Matrix I I ℂ) :
    (fromBlocks 0 B C 0).frobeniusNorm^2 = B.frobeniusNorm^2+C.frobeniusNorm^2 := by
  rw [gram_frobenius,fromBlocks_conjTranspose,fromBlocks_multiply,block_trace]
  simp only [conjTranspose_zero,Matrix.mul_zero,zero_add,add_zero,Complex.add_re,
    ← gram_frobenius]

omit [DecidableEq I] [DecidableEq J] in
theorem edge_comm (W : Matrix I J ℂ) (H : Matrix I I ℂ) :
    let E := fromBlocks 0 Hᴴ H 0
    let Q := double W*(double W)ᴴ
    let C := W*Wᴴ*H-H*(W*Wᴴ)
    Q*E-E*Q = fromBlocks 0 (-Cᴴ) C 0 := by
  intro E Q C
  unfold Q E C double
  simp only [fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,Matrix.zero_mul,
    Matrix.mul_zero,zero_add,add_zero,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_conjTranspose,neg_sub]
  ext i j
  cases i <;> cases j <;> simp

omit [DecidableEq J] in
theorem edge_leak (U : G →* Matrix I I ℂ) (W : Matrix I J ℂ) (z : G)
    (le : (W*Wᴴ*U z-U z*(W*Wᴴ)).frobeniusNorm ≤ √(Fintype.card J:ℝ)/K^20) :
    (double W*(double W)ᴴ*edge U z-edge U z*(double W*(double W)ᴴ)).frobeniusNorm ≤
      2*√(Fintype.card (J ⊕ J):ℝ)/K^20 := by
  let C := W*Wᴴ*U z-U z*(W*Wᴴ)
  have t := edge_comm W (U z)
  dsimp only at t
  rw [edge,t]
  have h : (fromBlocks 0 (-Cᴴ) C 0).frobeniusNorm ≤ 2*C.frobeniusNorm := by
    have p := frobeniusNorm_nonneg C
    apply le_of_sq_le_sq _ (by positivity)
    rw [off_square,frobeniusNorm_neg,frobeniusNorm_conjTranspose]
    linarith only [sq_nonneg C.frobeniusNorm]
  apply h.trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sqrt_le_sqrt
  rw [Fintype.card_sum,Nat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq I] in
theorem trace_error_eq (iso : Pᴴ*P = 1) (X A : Matrix I I ℂ) :
    (Pᴴ*X*P)*(Pᴴ*A*P)-Pᴴ*(X*A)*P =
    Pᴴ*(X*(P*Pᴴ)-P*Pᴴ*X)*(A*P) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc _ (P*Pᴴ) X,
    ← Matrix.mul_assoc Pᴴ P Pᴴ,iso,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem trace_error (iso : Pᴴ*P = 1) (ha : A ∈ unitaryGroup I ℂ)
    (le : (P*Pᴴ*X-X*(P*Pᴴ)).frobeniusNorm ≤ 2*√(Fintype.card J:ℝ)/K^20) :
    |(trace ((Pᴴ*X*P)*(Pᴴ*A*P))).re-(trace (Pᴴ*(X*A)*P)).re| ≤
      2*(Fintype.card J:ℝ)/K^20 := by
  have h : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp ha
  have po : P.opNorm ≤ 1 := (opNorm_le_iff_conjTranspose_mul_self_le zero_le_one).mpr
    (by rw [iso,one_pow,one_smul])
  have q := frobeniusNorm_isometry_mul iso (1:Matrix J J ℂ)
  rw [Matrix.mul_one,frobeniusNorm_one] at q
  rw [← Complex.sub_re,← trace_sub,trace_error_eq iso]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_trace_mul_le_frobeniusNorm _ _).trans
  rw [frobeniusNorm_isometry_mul h,q]
  have o : Pᴴ.opNorm ≤ 1 := (opNorm_conjTranspose _).trans_le po
  apply (mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le_opNorm_mul _ _)
    (sqrt_nonneg _)).trans
  rw [frobeniusNorm_sub_comm]
  apply (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (frobeniusNorm_nonneg _) o).trans le)
    (sqrt_nonneg _)).trans_eq
  rw [div_mul_eq_mul_div,mul_assoc,Real.mul_self_sqrt (by positivity)]

end Cycle
end BabaiDiameter.LogLog.Quantum
