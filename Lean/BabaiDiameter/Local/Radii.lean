import BabaiDiameter.Local.Scale

/-! The two radius choices and every subsequent enlargement fit inside L to the sixth. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Window
open Real Finset
variable {c : ℝ} {C : Constants c} {L W H ε : ℝ} (w : Window C L W H ε)
include w

theorem square : C.K ≤ L^2 := w.large.trans (le_self_pow₀
  (by linarith only [w.log_large]) (by norm_num))

theorem five : 5 ≤ L^6 :=
  le_trans (by linarith only [w.log_large] : 5 ≤ L) (le_self_pow₀
    (by linarith only [w.log_large]) (by norm_num))

theorem count : 0 < ⌈L^2⌉₊ :=
  Nat.ceil_pos.mpr (pow_pos w.lpos 2)

theorem radius :
    (400*(2:ℝ)^C.N)*((1+⌈L^2⌉₊)*(1+⌈L^2⌉₊*2)) ≤ L^6 := by
  have size := Nat.ceil_lt_add_one (sq_nonneg L)
  have ge : 1 ≤ L^2 := by linarith only [w.square,C.basic]
  have a : 1+(⌈L^2⌉₊:ℝ) ≤ 3*L^2 := by linarith only [size,ge]
  have b : 1+(⌈L^2⌉₊:ℝ)*2 ≤ 5*L^2 := by linarith only [size,ge]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul a b (by positivity) (by positivity)) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right (C.radius.trans w.square)
    (show 0 ≤ L^4 by positivity)]

theorem cost :
    w.scale.h/1000 ≤ ⌈L^2⌉₊*(w.scale.ζ*w.scale.n/100) := by
  have wide : 1000*W ≤ (⌈L^2⌉₊:ℝ)*C.ζ := by
    have size := mul_le_mul_of_nonneg_left (Nat.le_ceil (L^2)) C.zp.le
    have step := mul_le_mul_of_nonneg_right
      (C.width.trans (mul_le_mul_of_nonneg_left w.large C.zp.le)) w.lpos.le
    linarith only [size,step,w.top,w.lpos]
  change H/1000 ≤ ⌈L^2⌉₊*(C.ζ*order H W/100)
  linarith only [w.bounds.2,w.hpos,mul_le_mul_of_nonneg_right wide
    (Nat.cast_nonneg (α := ℝ) (order H W))]

theorem volume : exp (H+H/10^6) ≤ w.scale.size :=
  exp_le_exp.mpr (by change H+H/10^6 ≤ H+H/1000; linarith only [w.hpos])

theorem tight : exp (H+H/10^6) ≤ exp (w.scale.h+w.scale.W*w.scale.n) :=
  exp_le_exp.mpr (by
    change H+H/10^6 ≤ H+W*order H W
    linarith only [w.bounds.2,w.hpos])

end BabaiDiameter.Testing.Window
