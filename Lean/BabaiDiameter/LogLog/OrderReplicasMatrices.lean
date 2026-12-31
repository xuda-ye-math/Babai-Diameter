import BabaiDiameter.LogLog.OrderReplicasSize

/-! Tensor with a trivial representation and normalize its state by the multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Replication
open Quantum.Replicas
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def action {G : Type} [Group G] (U : G →* Matrix I I ℂ) (n : ℕ) :
    G →* Matrix (I × Fin n) (I × Fin n) ℂ where
  toFun x := liftMat n (U x)
  map_one' := by rw [map_one,liftMat,one_kronecker_one]
  map_mul' x y := by
    rw [map_mul,liftMat,liftMat,liftMat,←mul_kronecker_mul,Matrix.one_mul]

def state (ρ : Matrix I I ℂ) (n : ℕ) := (n:ℝ)⁻¹ • liftMat n ρ

omit [DecidableEq I] in
theorem trace_scale (np : 0 < n) (T : Matrix I I ℂ) :
    (state T n).trace = T.trace := by
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
  rw [state,liftMat,trace_smul,trace_kronecker,trace_one,Fintype.card_fin,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp

omit [DecidableEq I] in
theorem state_ok (np : 0 < n) {ρ : Matrix I I ℂ} (st : Quantum.State ρ) :
    Quantum.State (state ρ n) :=
  ⟨(st.1.kronecker PosSemidef.one).smul (by positivity),(trace_scale np ρ).trans st.2⟩

omit [DecidableEq I] in
theorem coefficient (np : 0 < n) (ρ T : Matrix I I ℂ) :
    (state ρ n * liftMat n T).trace = (ρ*T).trace := by
  rw [←trace_scale np (ρ*T),state,state,Matrix.smul_mul,liftMat,liftMat,liftMat,
    ←mul_kronecker_mul,Matrix.one_mul]

omit [DecidableEq I] in
theorem domination (np : 0 < n) {P ρ : Matrix I I ℂ} {K d : ℝ}
    (dom : P ≤ (K^3*d) • ρ) :
    liftMat n P ≤ (K^3*(d*n)) • state ρ n := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
  apply (kronecker_le_kronecker_right dom PosSemidef.one).trans
  rw [state,smul_smul,show K^3*(d*n)*(n:ℝ)⁻¹ = K^3*d by field_simp,smul_kronecker]

omit [DecidableEq I] in
theorem isometry {J : Type} [Fintype J] [DecidableEq J]
    {X : Matrix I J ℂ} {P : Matrix I I ℂ} (iso : Xᴴ*X=1) (ran : X*Xᴴ=P) (n : ℕ) :
    let W := X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
    Wᴴ*W=1 ∧ W*Wᴴ = liftMat n P := by
  dsimp only
  rw [conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,←mul_kronecker_mul,
    iso,ran,Matrix.one_mul,one_kronecker_one]
  exact ⟨rfl,rfl⟩

omit [DecidableEq I] in
theorem motion (n : ℕ) {P T : Matrix I I ℂ} {K d : ℝ} (dp : 0 ≤ d)
    (move : (P*T-T*P).frobeniusNorm ≤ √d/K^20) :
    (liftMat n P * liftMat n T-liftMat n T * liftMat n P).frobeniusNorm ≤
      √(d*n)/K^20 := by
  have eq : liftMat n P * liftMat n T-liftMat n T * liftMat n P = liftMat n (P*T-T*P) := by
    unfold liftMat
    rw [←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sub_apply,kronecker_apply,sub_mul]
  rw [eq,liftMat,frobeniusNorm_kronecker,frobeniusNorm_one,Fintype.card_fin,
    sqrt_mul dp,←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right move (sqrt_nonneg _)

end Replication

end BabaiDiameter.LogLog.Orders
