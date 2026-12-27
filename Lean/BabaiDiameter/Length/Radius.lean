import BabaiDiameter.Length.Soluble

/-! A polynomial allowance for the length of derived words. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers Subgroup
variable {G : Type*} [Group G]

variable {X Y s : ℝ}

theorem polynomial (hx : 1 ≤ X) (huge : 2 ≤ log X) :
    (4:ℝ)^total X ≤ X^(10^7) := by
  have x : 0 < X := by linarith
  have le := log_le_log (by linarith : 0 < 1+X) (by linarith : 1+X ≤ 2*X)
  rw [log_mul (by norm_num) x.ne'] at le
  have z : 0 ≤ log (1+X) := log_nonneg (by linarith)
  have u : (total X : ℝ) ≤ 10^6*(1+log (1+X)) := Nat.floor_le (by positivity)
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  have bound : log 4 ≤ 3 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  norm_num only [Nat.cast_pow,Nat.cast_ofNat]
  linarith only [huge,u,le,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) (total X))]

theorem cost_le (hx : 1 ≤ X) (hs : 0 ≤ s) :
    overhead s X ≤ 6 * X * s := by
  have e := Nat.ceil_lt_add_one (show 0 ≤ 2*X by linarith)
  unfold overhead
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem central_fit (hy : 16 ≤ Y) (hs : 0 ≤ s) {l : ℕ} (hle : (4:ℝ)^l ≤ Y) :
    4^l*(s*Y^30 + 2*overhead s Y) ≤ s*Y^40 := by
  have one : 1 ≤ Y := by linarith
  have y : 0 ≤ Y := by linarith
  have le : Y ≤ Y^30 := le_self_pow₀ one (by decide)
  have h : overhead s Y ≤ 6*(s*Y^30) := (cost_le one hs).trans (by
    linarith only [mul_le_mul_of_nonneg_left le hs])
  have up : 13*Y^31 ≤ Y^40 := by
    apply le_trans _ (pow_le_pow_right₀ one (show 32 ≤ 40 by decide))
    rw [show (32:ℕ)=31+1 from rfl,pow_succ' Y 31]
    exact mul_le_mul_of_nonneg_right (show (13:ℝ) ≤ Y by linarith) (pow_nonneg y 31)
  have sum : s*Y^30 + 2*overhead s Y ≤ 13*(s*Y^30) := by linarith only [h]
  have nn := overhead_nn (X:=Y) hs
  apply (mul_le_mul hle sum (by positivity) y).trans
  linarith only [mul_le_mul_of_nonneg_left up hs]

end BabaiDiameter.Length
