import BabaiDiameter.LogLog.WordTwirlWeight

/-! Commuting past a product and past the positive weight. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.WordTwirl
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

variable {I : Type} [Fintype I] [DecidableEq I] {A U V W : Matrix I I ℂ} {δ : ℝ}

omit [DecidableEq I] in
theorem product_error {a b x y : ℝ} (hu : U.opNorm ≤ a) (hv : V.opNorm ≤ b)
    (cu : (A*U-U*A).opNorm ≤ x) (cv : (A*V-V*A).opNorm ≤ y) :
    (A*(U*V)-U*V*A).opNorm ≤ x*b + a*y := by
  apply (opNorm_sub_le_add_sub _ (U*A*V) _).trans
  rw [← Matrix.mul_assoc,← Matrix.sub_mul,Matrix.mul_assoc U A,Matrix.mul_assoc U V,← Matrix.mul_sub]
  exact add_le_add
    ((opNorm_mul_le _ _).trans (mul_le_mul cu hv (opNorm_nonneg _) ((opNorm_nonneg _).trans cu)))
    ((opNorm_mul_le _ _).trans (mul_le_mul hu cv (opNorm_nonneg _) ((opNorm_nonneg _).trans hu)))

theorem diff_comm (h : (A*U-U*A).opNorm ≤ δ) :
    (A*(1-U)-(1-U)*A).opNorm ≤ δ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,sub_sub_sub_cancel_left,
    opNorm_sub_comm]
  exact h

theorem weight_comm (unit : U ∈ unitaryGroup I ℂ) (bound : (A*U-U*A).opNorm ≤ δ) :
    (A*weight U-weight U*A).opNorm ≤ δ := by
  have left := diff_comm (commutator_adjoint unit bound)
  have norm := diff_norm (show Uᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem unit)
  rw [weight,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,opNorm_real_smul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),conjTranspose_sub,conjTranspose_one]
  have mul := product_error norm (diff_norm unit) left (diff_comm bound)
  linarith only [mul]

theorem weighted_comm (u : U ∈ unitaryGroup I ℂ) (v : V ∈ unitaryGroup I ℂ)
    (w : W ∈ unitaryGroup I ℂ)
    (a : (A*U-U*A).opNorm ≤ δ) (b : (A*V-V*A).opNorm ≤ δ) (c : (A*W-W*A).opNorm ≤ δ) :
    (A*(Uᴴ*V*weight W)-Uᴴ*V*weight W*A).opNorm ≤ 3*δ := by
  have adj : Uᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem u
  have first := commutator_mul adj v (commutator_adjoint u a) b
  have h := product_error (opNorm_le_one_of_unitary ((unitaryGroup I ℂ).mul_mem adj v))
    (weight_norm w) first (weight_comm w c)
  exact h.trans_eq (by ring)

end BabaiDiameter.LogLog.Quantum.WordTwirl
