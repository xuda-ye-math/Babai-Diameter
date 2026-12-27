import BabaiDiameter.Balance.Rotate

/-! Phase-adjusted movement in a prescribed matrix direction. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix HS Balance
open scoped ComplexConjugate
variable {I : Type*} [Fintype I] {A H : Matrix I I ℂ}
  {c d : ℂ} (B : Matrix I I ℂ)

noncomputable def speed (B A : Matrix I I ℂ) (c : ℂ) :=
  (A*B-c • B).frobeniusNorm

theorem speed_op (A D : Matrix I I ℂ) (c : ℂ) :
    speed B A c ≤ (A-D).opNorm*B.frobeniusNorm + speed B D c := by
  apply (frobeniusNorm_sub_le_add_sub _ (D*B) _).trans
  rw [← Matrix.sub_mul]
  exact add_le_add_left (frobeniusNorm_mul_le_opNorm_mul _ _) _

variable [DecidableEq I]

theorem at_one (A : Matrix I I ℂ) :
    speed B A 1 = ((A-1)*B).frobeniusNorm := by
  rw [speed,one_smul,Matrix.sub_mul,Matrix.one_mul]

theorem speed_mul (h : H ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) (c : ℂ) (hd : ‖d‖ = 1) :
    speed B (H*A) (c*d) ≤ speed B A d + speed B H c := by
  rw [speed,Matrix.mul_assoc,mul_comm c d,mul_smul]
  apply (frobeniusNorm_sub_le_add_sub _ (d • (H*B)) _).trans
  rw [← Matrix.mul_smul,← Matrix.mul_sub,isometry h,Matrix.mul_smul,← smul_sub,
    frobeniusNorm_smul,hd,one_mul]
  exact le_rfl

theorem speed_adj (h : H ∈ unitaryGroup I ℂ) (hc : ‖c‖ = 1) :
    speed B Hᴴ (conj c) = speed B H c := by
  have eq : conj c * c = 1 := by rw [Complex.conj_mul',hc]; norm_num
  rw [speed,← isometry h,Matrix.mul_sub,← Matrix.mul_assoc,show H*Hᴴ = 1 from h.2,
    Matrix.one_mul,Matrix.mul_smul]
  have id : B = conj c • c • B := by rw [← mul_smul,eq,one_smul]
  conv_lhs => enter [1,1]; rw [id]
  rw [← smul_sub,frobeniusNorm_smul,Complex.norm_conj,hc,one_mul,frobeniusNorm_sub_comm]
  rfl

theorem rotate_speed (h : H ∈ unitaryGroup I ℂ) (u : A ∈ unitaryGroup I ℂ) (hc : ‖c‖ = 1) :
    speed B (rot H A) c ≤ speed B A c + 2*(H*B-B*H).frobeniusNorm := by
  have step : speed B (rot H A) c = speed (Hᴴ*B) A c := by
    rw [speed,rot,← isometry (adj h),Matrix.mul_sub,Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Hᴴ H,show Hᴴ*H = 1 from h.1,Matrix.one_mul]
    rfl
  have swap : (Hᴴ*B-B*Hᴴ).frobeniusNorm = (H*B-B*H).frobeniusNorm := by
    rw [← isometry h,← right h (H*(Hᴴ*B-B*Hᴴ)),Matrix.mul_sub,← Matrix.mul_assoc,
      show H*Hᴴ = 1 from h.2,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc H (B*Hᴴ),Matrix.mul_assoc B Hᴴ,
      show Hᴴ*H = 1 from h.1,Matrix.mul_one,frobeniusNorm_sub_comm]
  rw [step,speed]
  apply (frobeniusNorm_sub_le_add_sub _ (A*(B*Hᴴ)) _).trans
  rw [← Matrix.mul_sub,isometry u,swap]
  apply (add_le_add_right (frobeniusNorm_sub_le_add_sub _ (c • (B*Hᴴ)) _) _).trans
  rw [← Matrix.mul_assoc,← Matrix.smul_mul,← Matrix.sub_mul,right (adj h),Matrix.smul_mul,
    ← smul_sub,frobeniusNorm_smul,hc,one_mul,frobeniusNorm_sub_comm (B*Hᴴ),swap,speed]
  exact le_of_eq (by ring)

end BabaiDiameter.Motion
