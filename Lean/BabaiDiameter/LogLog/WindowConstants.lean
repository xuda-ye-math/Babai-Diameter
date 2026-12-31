import BabaiDiameter.LogLog.WindowInterval

/-! Bounds for all density caps, center radii and scales in the reset
argument. The number of stages is a local log-volume bound. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}

variable {U q : ℕ}

def reserve (U : ℕ) (X : ℝ) (q : ℕ) := ((U:ℝ)+1-q)*X^6
def ceiling (U : ℕ) (X : ℝ) (q : ℕ) := reserve U X q + X^5
def cost (q : ℕ) (X : ℝ) := (1+10*(q:ℝ))/X
def deviation (q : ℕ) (X : ℝ) := 20*(q:ℝ)^2/X

theorem reserve_bounds (reg : Regime k X) (le : 2*(U:ℝ) ≤ X) (t : q ≤ U) :
    X^6 ≤ reserve U X q ∧ reserve U X q ≤ X^7 := by
  have xp := reg.positive
  unfold reserve
  have a : (q:ℝ) ≤ U := Nat.cast_le.mpr t
  constructor
  · exact le_mul_of_one_le_left (by positivity) (by linarith)
  rw [pow_succ' X 6]
  exact mul_le_mul_of_nonneg_right (by linarith [reg.large,Nat.cast_nonneg (α:=ℝ) q]) (by positivity)

theorem ceiling_bounds (reg : Regime k X) (le : 2*(U:ℝ) ≤ X) (t : q ≤ U) :
    X^2 ≤ ceiling U X q ∧ ceiling U X q ≤ X^8 := by
  have xp := reg.positive
  obtain ⟨a,b⟩ := reserve_bounds reg le t
  unfold ceiling
  constructor
  · exact ((pow_le_pow_right₀ reg.xpos (by decide : 2 ≤ 6)).trans a).trans
      (le_add_of_nonneg_right (by positivity))
  linarith only [b,pow_le_pow_right₀ reg.xpos (by decide : 5 ≤ 7),
    mul_le_mul_of_nonneg_right (by linarith [reg.large] : 2 ≤ X) (pow_nonneg xp.le 7)]

theorem enough (reg : Regime k X) (q : ℕ) :
    ceiling U X (q+1) + X^2 + X^5 ≤ reserve U X q := by
  have xp := reg.positive
  unfold ceiling reserve
  rw [Nat.cast_succ]
  linarith only [pow_le_pow_right₀ reg.xpos (by decide : 2 ≤ 5),
    mul_le_mul_of_nonneg_right (by linarith [reg.large] : 3 ≤ X) (pow_nonneg xp.le 5)]

theorem cost_step (q : ℕ) (X : ℝ) : cost (q+1) X = cost q X + 10/X := by
  unfold cost
  rw [Nat.cast_succ]
  ring

theorem budget (reg : Regime k X) (pay : 1000*(U:ℝ)^2 ≤ X) (t : q ≤ U) :
    2*(U:ℝ) ≤ X ∧ (1/X ≤ cost q X) ∧ (cost q X)^2 ≤ 1/100 ∧
    deviation q X ≤ 1/8 ∧ deviation q X + (cost q X + 4/X) ≤ deviation (q+1) X := by
  have xp := reg.positive
  have a : (q:ℝ) ≤ U := Nat.cast_le.mpr t
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  unfold cost deviation
  refine ⟨?_,div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) q]) xp.le,?_,?_,?_⟩
  · linarith only [pay,sq_nonneg ((U:ℝ)-1),reg.large]
  · have h : (1+10*(q:ℝ))/X ≤ 1/10 := by
      rw [div_le_iff₀ xp]
      linarith only [pay,a,sq_nonneg ((U:ℝ)-1),reg.large]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by norm_num)
  · rw [div_le_iff₀ xp]
    linarith only [pay,b,sq_nonneg (U:ℝ)]
  rw [Nat.cast_succ,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) q]) xp.le

theorem prices (reg : Regime k X) (le : 2*(U:ℝ) ≤ X) {B : ℝ} (pos : exp (-3*(U:ℝ)) ≤ B)
    (small : B ≤ 1/radiusScale k X ^ 3200) :
    exp (-3*X) ≤ B / radiusScale k X ^ 1002 ∧
    radiusScale k X ^ 3 * B ≤ 1/radiusScale k X ^ 3000 ∧
    log (radiusScale k X ^ 3 * B) - log (B / radiusScale k X ^ 1002) ≤ logRange k X := by
  have bp := (exp_pos _).trans_le pos
  have qp : 0 < radiusScale k X := exp_pos _
  have q : 1 ≤ radiusScale k X := by linarith [reg.scale_large]
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans _ pos
    rw [radiusScale,← exp_nat_mul,Nat.cast_ofNat,← exp_add,exp_le_exp]
    linarith only [parameter_small reg,le,reg.parameter_positive]
  · apply (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ radiusScale k X ^ 3)).trans
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ q (by decide)
  rw [log_mul (by positivity) bp.ne', log_div bp.ne' (by positivity),
    log_pow,log_pow,radiusScale,log_exp,Nat.cast_ofNat,Nat.cast_ofNat,logRange]
  linarith only [mul_le_mul_of_nonneg_left reg.log_high reg.parameter_positive.le,reg.parameter_positive]

theorem price_drop (reg : Regime k X) {q : ℕ} {E B : ℝ}
    (high : B ≤ 1/radiusScale k X^3200)
    (decay : B ≤ exp (-4*(q:ℝ)))
    (drop : E ≤ B / radiusScale k X^1000) :
    E ≤ 1/radiusScale k X^4000 ∧ radiusScale k X^410 * E ≤ 1/radiusScale k X^3200 ∧
    radiusScale k X^410 * E ≤ exp (-4*((q+1:ℕ):ℝ)) := by
  have q1 : 1 ≤ radiusScale k X := by linarith [reg.scale_large]
  have qp : 0 < radiusScale k X := exp_pos _
  have le : radiusScale k X^410 * E ≤ B/radiusScale k X^590 := by
    apply (mul_le_mul_of_nonneg_left drop (by positivity : 0 ≤ radiusScale k X^410)).trans_eq
    field_simp
  refine ⟨?_,le.trans ((div_le_self ((by positivity : 0 ≤ 1 / radiusScale k X^3200))
    (one_le_pow₀ q1)).trans' (div_le_div_of_nonneg_right high (by positivity))),le.trans ?_⟩
  · apply (drop.trans (div_le_div_of_nonneg_right high (by positivity : 0 ≤ radiusScale k X^1000))).trans
    rw [div_div,← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q1 (by decide))
  apply (div_le_div_of_nonneg_right decay (by positivity : 0 ≤ radiusScale k X^590)).trans
  rw [Nat.cast_succ,div_le_iff₀ (by positivity),radiusScale,← exp_nat_mul,Nat.cast_ofNat,← exp_add,exp_le_exp]
  linarith only [reg.parameter_bounds.1,reg.log_high]

end BabaiDiameter.LogLog.Window
