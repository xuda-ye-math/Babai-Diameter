import BabaiDiameter.Local.Constants

/-! Choosing the integer moment order from the asymptotic window. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Finset Moments
variable {c : ℝ}

/-- L denotes the logarithm of the ambient scale. -/
structure Window (C : Constants c) (L W H ε : ℝ) : Prop where
  large : C.K ≤ L
  wide : C.K ≤ W
  top : W ≤ 5*L
  growth : C.K*W*L ≤ H
  en : 0 ≤ ε
  error : ε ≤ exp (-(600*L))

noncomputable def order (H W : ℝ) := ⌊H/(4000*W)⌋₊

namespace Window
variable {C : Constants c} {L W H ε : ℝ} (w : Window C L W H ε)
include w

theorem log_large : 10^10 ≤ L := C.basic.trans w.large
theorem width : 10^10 ≤ W := C.basic.trans w.wide
theorem wpos : 0 < W := lt_of_lt_of_le (by norm_num) w.width
theorem lpos : 0 < L := lt_of_lt_of_le (by norm_num) w.log_large
theorem height : 10^10*W ≤ H :=
  (mul_le_mul_of_nonneg_right C.basic w.wpos.le).trans
    ((le_mul_of_one_le_right (mul_nonneg (by linarith only [C.basic]) w.wpos.le)
      (by linarith only [w.log_large])).trans w.growth)
theorem hpos : 0 < H := lt_of_lt_of_le (by have := w.wpos; positivity) w.height

theorem bounds : 4000*W*order H W ≤ H ∧ H ≤ 8000*W*order H W := by
  have wp := w.wpos
  have hp := w.hpos
  have ep : 0 < 4000*W := by positivity
  have f := (le_div_iff₀ ep).mp (Nat.floor_le (by positivity : 0 ≤ H/(4000*W)))
  have l := (div_lt_iff₀ ep).mp (Nat.lt_floor_add_one (H/(4000*W)))
  unfold order
  constructor <;> linarith only [l,f,w.height,wp]

theorem many : C.K*L ≤ 8000*order H W := by
  apply le_of_mul_le_mul_left _ w.wpos
  linarith only [w.growth,w.bounds.2]

theorem nlarge : C.K ≤ order H W := by
  linarith only [w.many,mul_le_mul_of_nonneg_left w.log_large
    (by linarith only [C.basic] : 0 ≤ C.K),C.basic]

theorem np : 0 < order H W := by
  have pos : 0 < (order H W:ℝ) := by linarith only [w.nlarge,C.basic]
  exact Nat.cast_pos.mp pos

theorem loss : 1000*W ≤ C.ζ*order H W := by
  linarith only [mul_le_mul_of_nonneg_left w.many C.zp.le,
    mul_le_mul_of_nonneg_right C.width w.lpos.le,w.top,w.lpos]

end Window
end BabaiDiameter.Testing
