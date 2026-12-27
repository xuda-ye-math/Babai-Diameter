import BabaiDiameter.Walk.Translation
import BabaiDiameter.Models.Window

/-! The reference law with mean stopping budget twice Q^200. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {A : Finset G} {k X : ℝ}

noncomputable def walkScale (k X : ℝ) : ℝ := exp (200 * (k * log X))

theorem walkScale_eq (k X : ℝ) : walkScale k X = radiusScale k X^200 := by
  rw [walkScale, radiusScale, ← exp_nat_mul, Nat.cast_ofNat]

namespace Regime
variable (reg : Regime k X)
include reg

theorem walkScale_large : 1 < walkScale k X := by
  unfold walkScale
  exact Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) reg.parameter_positive)

theorem twice_walkScale : 1 < 2 * walkScale k X := by linarith [reg.walkScale_large]

theorem log_square : log X ^ 2 ≤ 4 * X := by
  have p := reg.log_pos
  have e := add_one_le_exp (log X / 2)
  rw [exp_half,exp_log reg.positive] at e
  nlinarith [sq_sqrt reg.positive.le]

theorem log_fraction : log X ≤ X / 1000 := by
  have ll := mul_le_mul_of_nonneg_right reg.log_high reg.log_pos.le
  nlinarith only [ll,reg.log_square,reg.log_pos]

theorem short_word_cost {m : ℝ} (mp : 1 ≤ m) (ms : m ≤ 20*X) :
    (2 * walkScale k X) * (2*m)^⌈2*X⌉₊ ≤ exp (X^2) := by
  have xp := reg.positive
  have ap : 0 < walkScale k X := zero_lt_one.trans reg.walkScale_large
  have pm : 0 < m := by linarith
  have first : log (2 * walkScale k X) ≤ 1 + 800 * X := by
    rw [log_mul (by norm_num) ap.ne',walkScale,log_exp]
    linarith only [log_two_lt_d9,reg.log_square,mul_le_mul_of_nonneg_right reg.big.le reg.log_pos.le]
  have second : log (2*m) ≤ 40 + X/1000 := by
    have le := log_le_log (by positivity : 0 < 2*m) (by linarith : 2*m ≤ 40*X)
    rw [log_mul (by norm_num) xp.ne'] at le
    linarith only [le,reg.log_fraction,log_le_self (by norm_num : (0:ℝ) ≤ 40)]
  have length : (⌈2*X⌉₊:ℝ) ≤ 3*X := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X),reg.xpos]
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow]
  have bound := mul_le_mul length second (log_nonneg (by linarith)) (by positivity)
  nlinarith only [first,bound,reg.large,mul_le_mul_of_nonneg_right reg.large xp.le]

end Regime

noncomputable def referenceLaw (reg : Regime k X) (adm : Admissible A) : Law G :=
  geometric (unifOn A ⟨1,adm.unit⟩) reg.twice_walkScale

theorem reference_translation (reg : Regime k X) (adm : Admissible A) (small : (A.card:ℝ) ≤ 20*X)
    {g : G} (hg : g ∈ ball A (⌈2*X⌉₊:ℝ)) :
    Dominated ((referenceLaw reg adm).map (fun x => x*g)) (referenceLaw reg adm) (exp (X^2)) ∧
    Dominated (Law.pure g) (referenceLaw reg adm) (exp (X^2)) := by
  have cp : 1 ≤ (A.card:ℝ) := by
    exact_mod_cast (show 1 ≤ A.card from Finset.card_pos.mpr ⟨1,adm.unit⟩)
  have cost := reg.short_word_cost cp small
  obtain ⟨tr,pt⟩ := geometric_translate reg.twice_walkScale
    (by linarith [reg.walkScale_large]) adm hg
  exact ⟨tr.mono ((le_mul_of_one_le_left (by positivity) reg.twice_walkScale.le).trans cost),
    pt.mono cost⟩

theorem reference_lower (reg : Regime k X) (adm : Admissible A) (small : (A.card:ℝ) ≤ 20*X)
    {g : G} (hg : g ∈ ball A (⌈2*X⌉₊:ℝ)) :
    exp (-(X^2)) ≤ (referenceLaw reg adm).mass g := by
  classical
  have h := (reference_translation reg adm small hg).2 g
  rw [Law.mass_pure,ite_eq_left rfl] at h
  rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
  exact h

end BabaiDiameter
