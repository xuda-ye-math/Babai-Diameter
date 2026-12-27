import BabaiDiameter.Width.Perfect

/-! The lifting budget fits well within the local domain. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P : Type*} [Group G] [Group H] [Group P] {μ ν : Law G} {s r t X Y : ℝ}

theorem steps (large : 16 ≤ Y) (le : X ≤ Y) :
    (⌈2*X⌉₊:ℝ)+1 ≤ 4*Y := by
  have h : (⌈2*X⌉₊:ℝ) ≤ ⌈2*Y⌉₊ := Nat.cast_le.mpr (Nat.ceil_mono (by linarith))
  linarith only [h,large,Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 2*Y)]

theorem budget {l : ℕ} (large : 16 ≤ Y) (le : X ≤ Y) (cost : (4:ℝ)^l ≤ Y) :
    ((⌈2*X⌉₊:ℝ)+1)*(16^l*1) ≤ Y^10 := by
  have one : 1 ≤ Y := by linarith
  have y : 0 ≤ Y := by linarith
  have p : (16:ℝ)^l ≤ Y^2 := by
    rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) cost 2
  rw [mul_one]
  refine (mul_le_mul (steps large le) p (by positivity) (by positivity)).trans ?_
  apply le_trans _ (pow_le_pow_right₀ one (show 4 ≤ 10 by decide))
  nlinarith only [mul_le_mul_of_nonneg_right (by linarith : 4 ≤ Y) (pow_nonneg y 3)]

theorem central_cost (sn : 0 ≤ s) (large : 16 ≤ Y) (le : X ≤ Y) :
    ((⌈2*X⌉₊:ℝ)+1)*(4*(2*s+2*s)) ≤ s*Y^3 := by
  have pos : 0 ≤ Y := by linarith
  have u : 64 ≤ Y^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right (steps large le) sn,
    mul_le_mul_of_nonneg_right u (mul_nonneg sn pos)]

end BabaiDiameter.Width
