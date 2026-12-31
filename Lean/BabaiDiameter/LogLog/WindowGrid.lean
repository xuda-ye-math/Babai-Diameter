import BabaiDiameter.Walk.Accuracy

/-! Each alphabet gets a separate interval of density caps. The small
center shifts and the number of rows are independent of the alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Real

def rows (X : ℝ) := ⌊X/4⌋₊
def cap (X R : ℝ) (j : ℕ) := R + ((j:ℝ)+2)*X^3
def width (X : ℝ) (j : ℕ) := 2/X - (j:ℝ)/X^2

theorem cap_succ (X R : ℝ) (j : ℕ) : cap X R (j+1) = cap X R j + X^3 := by
  rw [cap,cap,Nat.cast_succ]
  ring

theorem width_succ (X : ℝ) (j : ℕ) : width X (j+1) = width X j - 1/X^2 := by
  rw [width,width,Nat.cast_succ]
  ring

variable {k X R : ℝ} {j : ℕ} (reg : Regime k X)
include reg

theorem count : X/8 ≤ (rows X : ℝ) := by
  unfold rows
  linarith only [Nat.lt_floor_add_one (X/4),reg.large]

theorem many : 0 < rows X := by
  exact Nat.cast_pos (α:=ℝ) |>.mp ((div_pos reg.positive (by norm_num)).trans_le (count reg))

theorem index (hj : j ≤ rows X + 1) : (j:ℝ) + 2 ≤ X / 2 := by
  have xp := reg.positive
  have le := Nat.cast_le (α := ℝ) |>.mpr hj
  rw [rows,Nat.cast_succ] at le
  linarith only [reg.large,le,Nat.floor_le (by positivity : 0 ≤ X/4)]

theorem center_bounds (hj : j ≤ rows X + 1) :
    1/X ≤ width X j ∧ width X j ≤ 2/X := by
  have xp := reg.positive
  unfold width
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  field_simp
  linarith only [index reg hj,reg.large]

theorem density_bounds (off : 0 ≤ R ∧ R ≤ X^7) (hj : j ≤ rows X + 1) :
    2 * X^3 ≤ cap X R j ∧ cap X R j ≤ X^8/2 := by
  have xp := reg.positive
  unfold cap
  constructor
  · linarith only [off.1,mul_nonneg (Nat.cast_nonneg j) (pow_nonneg xp.le 3)]
  have le := mul_le_mul_of_nonneg_right (index reg hj) (pow_nonneg xp.le 3)
  linarith only [le,off.2,pow_le_pow_right₀ reg.xpos (by decide : 4 ≤ 7),
    mul_le_mul_of_nonneg_right (by linarith [reg.large] : 4 ≤ X) (pow_nonneg xp.le 7),
    pow_nonneg xp.le 7]

theorem selection_bound :
    logRange k X / rows X + log 17 / halvings k X +
      logRange k X / ((rows X : ℝ) * halvings k X) +
      logRange k X / ((commutatorDepth k X : ℝ) * halvings k X) ≤ selectionError k := by
  have xp := reg.positive
  have kp := reg.k_pos
  have sp := reg.sqrt_k.1
  have np := many reg
  have mp := reg.halvings_pos
  have ip := reg.depth_pos
  have up := reg.parameter_positive
  have lp := reg.log_pos
  have ln : 0 ≤ logRange k X := by unfold logRange; positivity
  have a : logRange k X / rows X ≤ 10^42 / √k := by
    rw [div_le_div_iff₀ (by positivity) sp]
    have u := reg.sqrt_k.2.trans reg.big.le
    have p : k * log X * log X * √k ≤ (log X)^4 := by
      rw [show (log X)^4 = log X * log X * log X * log X by ring]
      gcongr
      exact reg.big.le
    have e := pow_div_factorial_le_exp (log X) lp.le 5
    rw [exp_log xp] at e
    norm_num [Nat.factorial] at e
    have b := mul_le_mul_of_nonneg_right (by linarith [reg.log_high] : 960 ≤ log X)
      (pow_nonneg lp.le 4)
    unfold logRange
    linarith only [count reg,p,e,b]
  have b : log 17 / halvings k X ≤ 3400 / √k := by
    rw [div_le_div_iff₀ (by positivity) sp]
    have low := le_mul_of_one_le_right kp.le (by linarith [reg.log_high] : 1 ≤ log X)
    linarith only [low,reg.sqrt_k.2,reg.halving_count,
      mul_le_mul_of_nonneg_right (log_le_self (by norm_num : (0:ℝ) ≤ 17)) sp.le]
  have c : logRange k X / ((rows X:ℝ) * halvings k X) ≤ 10^42 / √k :=
    (div_le_div_of_nonneg_left ln (by positivity)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ halvings k X from mp)))).trans a
  have d : logRange k X / ((commutatorDepth k X:ℝ) * halvings k X) ≤ (200*10^42) / √k := by
    rw [div_le_div_iff₀ (by positivity) sp]
    have p := mul_le_mul reg.depth_count reg.halving_count (by positivity) (by positivity)
    unfold logRange
    linarith only [p]
  unfold selectionError
  apply (add_le_add (add_le_add (add_le_add a b) c) d).trans
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) sp.le

end BabaiDiameter.LogLog.Window
