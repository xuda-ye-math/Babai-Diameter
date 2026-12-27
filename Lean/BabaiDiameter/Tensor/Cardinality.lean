import BabaiDiameter.Tensor.Choose

/-! A finite coherence bound in the form required for the short commuting sets. -/
set_option autoImplicit false
namespace BabaiDiameter.Tensor
open Matrix Finset Real
open scoped ComplexConjugate Classical
variable {I J : Type*} [Fintype I] [Fintype J] {n d : ℕ} {z t Y : ℝ} {K : Matrix J J ℂ}

theorem cardinality [Nonempty J] (h : K.IsHermitian) (diag : ∀ x, K x x = 1)
    (off : ∀ x y, x ≠ y → ‖K x y‖ ≤ z) {a b : J → I → ℂ}
    (e : ∀ x y, K x y = ∑ i, a x i * b y i) (z0 : 0 ≤ z) (small : z ≤ 1/10)
    (y : 10 ≤ Y) (size : (Fintype.card I:ℝ) ≤ Y) :
    log (Fintype.card J) ≤ 60*(1+Fintype.card I*z^2)*log Y := by
  let d := Fintype.card I
  let n := ⌈20*d*z^2⌉₊ + 1
  have pn : 0 < n := Nat.succ_pos _
  have lo : 20*d*z^2 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hi : (n:ℝ) ≤ 20*d*z^2 + 2 := by
    rw [show n = _ + 1 from rfl,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*d*z^2)]
  have b := packing h diag off e (gain pn z0 small lo)
  have cap : ((d+n:ℕ):ℝ) ≤ Y^2 := by
    rw [Nat.cast_add]
    have t : (d:ℝ) ≤ Y := size
    nlinarith only [hi,t,y,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ z0 small 2) (Nat.cast_nonneg (α:=ℝ) d)]
  apply (high pn cap Fintype.card_pos b (by linarith)).trans
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith))
  change 3*(n:ℝ) ≤ 60*(1+d*z^2)
  linarith only [hi]

end BabaiDiameter.Tensor
