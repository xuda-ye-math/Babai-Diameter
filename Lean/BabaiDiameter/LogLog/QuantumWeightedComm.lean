import BabaiDiameter.LogLog.QuantumWeightedLower

/-! Moving a conjugated letter across a block uses three commutator
bounds. The second tensor factor contributes no additional error. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {M U V : Matrix ι ι ℂ} {u v : ℝ}

theorem commutator_adjoint (hu : U ∈ unitaryGroup ι ℂ)
    (comm : (M * U - U * M).opNorm ≤ u) : (M * Uᴴ - Uᴴ * M).opNorm ≤ u := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have t : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [opNorm_sub_comm,← opNorm_unitary_mul (show Uᴴ ∈ unitaryGroup ι ℂ from Unitary.star_mem hu),
    ← opNorm_mul_unitary _ (show Uᴴ ∈ unitaryGroup ι ℂ from Unitary.star_mem hu),
    Matrix.mul_sub,← Matrix.mul_assoc Uᴴ U,h,Matrix.one_mul,Matrix.sub_mul,
    Matrix.mul_assoc Uᴴ (M * U),Matrix.mul_assoc M,t,Matrix.mul_one] at comm
  exact comm

theorem commutator_mul (hu : U ∈ unitaryGroup ι ℂ) (hv : V ∈ unitaryGroup ι ℂ)
    (h : (M * U - U * M).opNorm ≤ u) (g : (M * V - V * M).opNorm ≤ v) :
    (M * (U * V) - U * V * M).opNorm ≤ u + v := by
  apply (opNorm_sub_le_add_sub _ (U * M * V) _).trans
  rw [← Matrix.mul_assoc,← Matrix.sub_mul,opNorm_mul_unitary _ hv,
    Matrix.mul_assoc U M,Matrix.mul_assoc U V,← Matrix.mul_sub,opNorm_unitary_mul hu]
  exact add_le_add h g

theorem commutator_sharp (hu : U ∈ unitaryGroup ι ℂ)
    (h : (M * U - U * M).opNorm ≤ u) :
    ((M ⊗ₖ (1:Matrix ι ι ℂ)) * sharp U - sharp U * (M ⊗ₖ (1:Matrix ι ι ℂ))).opNorm ≤ u := by
  rw [sharp,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    ← kron_sub,opNorm_kronecker]
  have bar : Uᴴᵀ ∈ unitaryGroup ι ℂ :=
    transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem hu)
  exact (mul_le_of_le_one_right (opNorm_nonneg _) (opNorm_le_one_of_unitary bar)).trans h

variable [Fintype κ] [DecidableEq κ] {X Y : κ → Matrix ι ι ℂ}
  {Q : Matrix (κ × ι) (κ × ι) ℂ}
  (ux : ∀ a, X a ∈ unitaryGroup ι ℂ) (uy : ∀ a, Y a ∈ unitaryGroup ι ℂ)
  (cx : ∀ a, (Q * ((1:Matrix κ κ ℂ) ⊗ₖ X a) - ((1:Matrix κ κ ℂ) ⊗ₖ X a) * Q).opNorm ≤ u)
  (cy : ∀ a, (Q * ((1:Matrix κ κ ℂ) ⊗ₖ Y a) - ((1:Matrix κ κ ℂ) ⊗ₖ Y a) * Q).opNorm ≤ u)
include ux uy cx cy

theorem block_comm (e b a : κ) :
    ((R X Y e b)ᴴ * testBlock Q b a - testBlock Q b a * (R X Y e b)ᴴ).opNorm ≤ 3*u := by
  have x := (block_commutator Q b a (X b)).trans (cx b)
  have y := (block_commutator Q b a (Y e)).trans (cy e)
  have adj : (Y e)ᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem (uy e)
  have h := commutator_mul ((unitaryGroup ι ℂ).mul_mem adj (ux b)) (uy e)
    (commutator_mul adj (ux b) (commutator_adjoint (uy e) y) x) y
  rw [opNorm_sub_comm,show 3*u = u+u+u by ring]
  exact commutator_adjoint (R_unit ux uy e b)
    (commutator_sharp (conjugated_unit ux (uy e) b) h)

theorem weighted_term {σ : Matrix (ι × ι) (ι × ι) ℂ} (hs : State σ) (e b a : κ) :
    (σ * ((R X Y e b)ᴴ * testBlock Q b a * R X Y e a)).trace.re -
      (σ * (testBlock Q b a * W X Y e b a)).trace.re ≤ 3*u := by
  apply hs.test_diff
  rw [W,← Matrix.mul_assoc (testBlock Q b a),← Matrix.sub_mul,opNorm_mul_unitary _ (R_unit ux uy e a)]
  exact block_comm ux uy cx cy e b a

end BabaiDiameter.LogLog.Quantum
