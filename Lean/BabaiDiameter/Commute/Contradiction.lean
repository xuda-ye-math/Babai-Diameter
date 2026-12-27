import BabaiDiameter.Commute.Both

/-! The combined components exceed the translated moment bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Averaging

theorem relative_loss {c η : ℝ} (cp : 0 < c) (cu : c ≤ 1)
    (hp : 0 ≤ η) (hs : η ≤ c^2/10^12) :
    1-c/10 ≤ (1-c/100)*(1-11*η) - 40000*η/(c/100) := by
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_right cu hp,
    mul_le_mul_of_nonneg_right hs cp.le,mul_nonneg (sq_nonneg c) hp,
    mul_le_mul_of_nonneg_left cu (sq_nonneg c),sq_nonneg c]

theorem incompatible {c η ζ t w y : ℝ} (cp : 0 < c) (cu : c ≤ 1)
    (hp : 0 ≤ η) (hs : η ≤ c^2/10^12) (zs : ζ ≤ η) (tp : 0 < t)
    (wp : c/2*t ≤ w) (upper : y ≤ (1+ζ)*t)
    (lower : (1-c/100)*((1-11*η)*(t+w)) - 40000*η*(t+w)/(c/100) ≤ y) : False := by
  have wn := (mul_pos (half_pos cp) tp).trans_le wp
  have loss := mul_le_mul_of_nonneg_right (relative_loss cp cu hp hs) (add_pos tp wn).le
  rw [sub_mul ((1-c/100)*(1-11*η)),div_mul_eq_mul_div,mul_assoc (1-c/100)] at loss
  have le : (1-c/10)*(t+w) ≤ y := loss.trans lower
  have small : ζ ≤ c/100 := by
    linarith only [zs,hs,mul_le_mul_of_nonneg_left cu cp.le,cp]
  linarith only [le,upper,mul_le_mul_of_nonneg_right small tp.le,
    mul_le_mul_of_nonneg_left wp (show 0 ≤ 1-c/10 by linarith only [cu]),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cu cp.le) tp.le,mul_pos cp tp]

variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t c η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ}

theorem Split.impossible (b : Split T M γ t c η) (e : Estimate T M γ t)
    (param : Precision s η) (cp : 0 < c) (cu : c ≤ 1) (hs : η ≤ c^2/10^12) : False := by
  have wp : c/2*t ≤ b.d^2*b.t₂ :=
    mul_le_mul b.lower b.size e.pos.le (sq_nonneg _)
  apply incompatible cp cu param.pos.le hs param.le e.pos wp (b.up e)
  have xp : 0 < c/100 := by positivity
  have left := lower_sq b.Y₁ b.B xp
  have right := lower_sq b.Y₂ (b.d • b.B₂) xp
  rw [frobeniusNorm_real_smul,mul_pow,sq_abs] at right
  have high : (1-11*η)*(t+b.d^2*b.t₂) ≤
      b.B.frobeniusNorm^2+b.d^2*b.B₂.frobeniusNorm^2 := by
    linarith only [b.left.lower,mul_le_mul_of_nonneg_left b.right.lower (sq_nonneg b.d)]
  have err : (b.Y₁-b.B).frobeniusNorm^2 + (b.Y₂-b.d • b.B₂).frobeniusNorm^2 ≤
      40000*η*(t+b.d^2*b.t₂) := by
    linarith only [b.recover_left,b.recover_right,b.left.pos]
  have de := div_le_div_of_nonneg_right err xp.le
  rw [add_div] at de
  linarith only [left,right,b.split,de,
    mul_le_mul_of_nonneg_left high (show 0 ≤ 1-c/100 by linarith only [cu])]

end BabaiDiameter.Testing
