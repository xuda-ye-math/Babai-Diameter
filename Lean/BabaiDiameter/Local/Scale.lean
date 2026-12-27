import BabaiDiameter.Local.Window

/-! The moment scale and phase parameters for the local theorem. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Window
open Real Finset Moments
variable {c : ℝ} {C : Constants c} {L W H ε : ℝ} (w : Window C L W H ε)
include w

theorem rare : exp (-W) ≤ C.ζ := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have big := mul_le_mul_of_nonneg_left
    (w.wide.trans (by linarith only [add_one_le_exp W] : W ≤ exp W)) C.zp.le
  linarith only [big,C.width]

theorem tiny : ε ≤ C.ζ/10000*exp (-(3*W)) := by
  have a : 10000 ≤ exp W := by linarith only [w.width,add_one_le_exp W]
  have b : exp (-W) ≤ 1/10000 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) a
  have le := mul_le_mul w.rare b (exp_pos _).le C.zp.le
  rw [mul_one_div] at le
  apply w.error.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    le (exp_pos (-(3*W))).le)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [w.top,w.lpos]

noncomputable def scale (w : Window C L W H ε) : Scale where
  h := H
  W := W
  ζ := C.ζ
  ε := ε
  n := order H W
  wp := by linarith only [w.width]
  zp := C.zp
  zs := C.zs
  np := w.np
  lower := by linarith only [w.bounds.1,w.hpos]
  loss := w.loss
  rare := w.rare
  en := w.en
  es := w.tiny

theorem param : Precision w.scale C.η := by
  refine ⟨C.hp,C.hs,C.tiny,?_,C.D,C.net,?_⟩
  · exact C.degree.trans (mul_le_mul_of_nonneg_left w.nlarge (sq_nonneg _))
  · have cap : log (C.D.card:ℝ) ≤ w.scale.n := C.phases.trans w.nlarge
    linarith only [cap,w.scale.hn,w.scale.npos]

theorem central : exp (H/(C.K*W)) ≤ w.scale.τ := by
  apply exp_le_exp.mpr
  change H/(C.K*W) ≤ C.ζ*order H W/100
  have wp := w.wpos
  have kp : 0 < C.K := by linarith only [C.basic]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right C.width
    (mul_nonneg wp.le (Nat.cast_nonneg (α := ℝ) (order H W))),w.bounds.2,w.hpos]

end BabaiDiameter.Testing.Window
