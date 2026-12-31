import BabaiDiameter.LogLog.QuantumBandGrid

/-! Crossing pairs are either in the selected strip or separated by a
gap in the square roots of the eigenvalues. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Band

variable {ι : Type} [Fintype ι] {d L K : ℝ}

def cut (θ x : ℝ) : ℝ := if θ ≤ √x then 1 else 0

theorem high {v x θ : ℝ} (vp : 0 < v) (xp : 0 ≤ x) (lo : √v/2 ≤ θ)
    (hit : θ ≤ √x) : v/4 ≤ x := by
  have t := pow_le_pow_left₀ (by positivity : 0 ≤ √v/2) (lo.trans hit) 2
  rw [div_pow,sq_sqrt vp.le,sq_sqrt xp] at t
  norm_num at t
  exact t

theorem separated {v m θ x y : ℝ} (vp : 0 < v) (mp : 0 < m)
    (xp : 0 ≤ x) (lo : √v/2 ≤ θ) (hx : θ ≤ √x) (hy : ¬θ ≤ √y) :
    v/4 ≤ charge θ (√v/(4*m)) x + 16*m^2*(√x-√y)^2 := by
  by_cases h : √x < θ + √v/(4*m)
  · rw [charge,ite_eq_left ⟨hx,h⟩]
    exact (high vp xp lo hx).trans (le_add_of_nonneg_right (by positivity))
  have e : √v/(4*m) ≤ √x-√y := by linarith only [h,hy]
  have q := pow_le_pow_left₀ (sqrt_nonneg v)
    ((div_le_iff₀ (by positivity)).mp e) 2
  rw [sq_sqrt vp.le,mul_pow,mul_pow] at q
  exact le_add_of_nonneg_of_le (charge_nonneg _ _ xp) (by linarith only [q,vp])

theorem cross {v m θ x y : ℝ} (vp : 0 < v) (mp : 0 < m)
    (lo : √v/2 ≤ θ) (xp : 0 ≤ x) (yp : 0 ≤ y) :
    (v/4)*(cut θ x-cut θ y)^2 ≤ charge θ (√v/(4*m)) x +
      charge θ (√v/(4*m)) y + 16*m^2*(√x-√y)^2 := by
  have nx := charge_nonneg θ (√v/(4*m)) xp
  have ny := charge_nonneg θ (√v/(4*m)) yp
  by_cases hx : θ ≤ √x <;> by_cases hy : θ ≤ √y <;> simp [cut,hx,hy]
  · positivity
  · linarith only [separated vp mp xp lo hx hy,ny]
  · rw [sub_sq_comm]
    linarith only [separated vp mp yp lo hy hx,nx]
  · positivity

end Band
end BabaiDiameter.LogLog.Quantum
