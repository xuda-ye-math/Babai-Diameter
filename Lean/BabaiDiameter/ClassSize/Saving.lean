import BabaiDiameter.ClassSize.Triple

/-! Keep a fixed logarithmic drop after the loss for central lifting. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Real

theorem parameters {N : ℝ} (high : 10^12 ≤ N) :
    ∃ m : ℕ, 3*(m:ℝ)+4 ≤ N/2^27 ∧ N/2^31 ≤ m-20 := by
  let m := ⌊N/2^30⌋₊
  have np : 0 ≤ N := by linarith only [high]
  have up : (m:ℝ) ≤ N/2^30 := Nat.floor_le (by positivity)
  have lo : N/2^30 < m + (1:ℝ) := Nat.lt_floor_add_one _
  exact ⟨m,by linarith only [up,high],by linarith only [lo,high]⟩

theorem savings {N L B C m : ℝ} (np : 0 < N) (bp : 0 ≤ B)
    (size : 2*N^2*L ≤ 5*B) (mp : 0 ≤ m) (lo : N/2^31 ≤ m-20)
    (bound : 3*m*B ≤ N*(m*(N*L)+2*(C+2*(N*L)))) :
    B / 2^100 ≤ C := by
  have step := mul_le_mul_of_nonneg_left size mp
  have le := mul_le_mul_of_nonneg_right lo bp
  apply le_of_mul_le_mul_left _ np
  linarith only [step,le,bound,size,mul_nonneg np.le bp]

variable {G : Type*} [Group G] [Finite G]

theorem centralizer {x : G} (low : log (Nat.card G)/2^100 ≤ log (cen x).index) :
    log (Nat.card (cen x)) ≤ (1-1/2^100)*log (Nat.card G) := by
  have e : (Nat.card (cen x):ℝ)*(cen x).index = Nat.card G := by
    exact_mod_cast (cen x).card_mul_index
  have le := congrArg log e
  rw [log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Nat.cast_pos.mpr Subgroup.index_pos).ne'] at le
  linarith only [low,le]

end BabaiDiameter.ClassSize
