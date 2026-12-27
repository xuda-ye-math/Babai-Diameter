import BabaiDiameter.Motion.Speed
import BabaiDiameter.Balance.Gram

/-! Exact matrix commutators before approximation in the model. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix HS Balance
open scoped ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
  {A H : Matrix I I ℂ} {c : ℂ} (B : Matrix I I ℂ)

noncomputable def bracket (H A : Matrix I I ℂ) := rot H A * Aᴴ

theorem bracket_speed (h : H ∈ unitaryGroup I ℂ) (u : A ∈ unitaryGroup I ℂ) (hc : ‖c‖ = 1) :
    speed B (bracket H A) 1 ≤ 2*speed B A c + 2*(H*B-B*H).frobeniusNorm := by
  have hr : rot H A ∈ unitaryGroup I ℂ := mul_mem (mul_mem h u) (adj h)
  have eq : c * conj c = 1 := by rw [mul_comm,Complex.conj_mul',hc]; norm_num
  have le := speed_mul B hr Aᴴ c ((Complex.norm_conj c).trans hc)
  rw [speed_adj B u hc,eq] at le
  exact le.trans (by linarith only [rotate_speed B h u hc])

theorem bracket_norm (h : H ∈ unitaryGroup I ℂ) (u : A ∈ unitaryGroup I ℂ) :
    (bracket H A - 1).frobeniusNorm = (H*A-A*H).frobeniusNorm := by
  rw [comm h,bracket,← right (adj u) (rot H A-A),Matrix.sub_mul,
    show A*Aᴴ = 1 from u.2]

theorem bracket_le (h : H ∈ unitaryGroup I ℂ) (u : A ∈ unitaryGroup I ℂ) :
    (bracket H A - 1).frobeniusNorm ≤ 2*(H-1).frobeniusNorm := by
  have eq : H*A-A*H = (H-1)*A-A*(H-1) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [bracket_norm h u,eq,two_mul]
  exact (frobeniusNorm_sub_le _ _).trans_eq (by rw [isometry u,right u])

theorem bracket_deviation (h : H ∈ unitaryGroup I ℂ) (u : A ∈ unitaryGroup I ℂ) :
    (bracket H A - 1).frobeniusNorm =
      ((H-1)*(A-1)-(A-1)*(H-1)).frobeniusNorm := by
  rw [bracket_norm h u]
  congr 1
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]
  abel

theorem rot_dev (h : H ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    rot H (A-1) = rot H A - 1 := by
  rw [rot,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,show H*Hᴴ = 1 from h.2,rot]

end BabaiDiameter.Motion
