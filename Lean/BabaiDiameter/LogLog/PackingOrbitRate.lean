import BabaiDiameter.LogLog.PackingOrbitDraw
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A sampling probability inverse in the logarithm suffices to find
one witness among a linear number of disjoint candidates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Orbit
open Real

private theorem geometric {x : ℝ} (le : x ≤ 1) (m : ℕ) :
    ((m:ℝ)+1)*x*(1-x)^m ≤ 1 := by
  have a : (1+(m:ℝ)*x)*(1-x)^m ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step : (1+((m:ℝ)+1)*x)*(1-x) ≤ 1+(m:ℝ)*x := by
        linarith only [show 0 ≤ ((m:ℝ)+1)*x^2 by positivity]
      rw [Nat.cast_succ,pow_succ',← mul_assoc]
      exact (mul_le_mul_of_nonneg_right step (pow_nonneg (sub_nonneg.mpr le) _)).trans ih
  exact (mul_le_mul_of_nonneg_right (by linarith only [le])
    (pow_nonneg (sub_nonneg.mpr le) _)).trans a

private theorem compare {r : ℕ} (rp : 1 ≤ (r:ℝ)) :
    (1+log r)^5 ≤ 360*(r:ℝ) := by
  have h := pow_div_factorial_le_exp (1+log r) (add_nonneg zero_le_one (log_nonneg rp)) 5
  rw [exp_add,exp_log (zero_lt_one.trans_le rp)] at h
  norm_num [Nat.factorial] at h
  linarith only [h,mul_le_mul_of_nonneg_right exp_one_lt_three.le (Nat.cast_nonneg r)]

def probability (r : ℕ) := (1+log (r:ℝ))⁻¹

theorem probability_bound {r : ℕ} (rp : 1 ≤ (r:ℝ)) :
    0 ≤ probability r ∧ probability r ≤ 1 ∧ log r * probability r ≤ 1 := by
  have nn := log_nonneg rp
  unfold probability
  refine ⟨by positivity,inv_le_one_of_one_le₀ (by linarith only [nn]),?_⟩
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem miss_cost {I : Type} [Fintype I] {r : ℕ} (rp : 1 ≤ (r:ℝ))
    {P : Finset I → Prop} (h : Plenty P r) :
    log r * (draw I (probability r)).pr (Miss P ∅) ≤ 4320 := by
  classical
  let p := probability r
  let m := r/12
  let t := (draw I p).pr (Miss P ∅)
  obtain ⟨h0,h1,_⟩ := probability_bound rp
  have le : t ≤ (1-p^4)^m := miss_bound h0 h1 h m (by
    rw [Finset.card_empty]
    unfold m
    omega)
  have tp : 0 ≤ t := Law.pr_nonneg _ _
  have step : ((m:ℝ)+1)*p^4*t ≤ 1 :=
    (mul_le_mul_of_nonneg_left le (by positivity)).trans
      (geometric (pow_le_one₀ h0 h1) m)
  have mr : (r:ℝ) ≤ 12*((m:ℝ)+1) := by
    exact_mod_cast (show r ≤ 12*(m+1) by unfold m; omega)
  have good : (r:ℝ)*p^4*t ≤ 12 := by
    linarith only [step,mul_le_mul_of_nonneg_right mr (mul_nonneg (pow_nonneg h0 4) tp)]
  have lp : 0 < 1+log r := by linarith only [log_nonneg rp]
  have prod : p^4*(1+log r)^5 = 1+log r := by
    unfold p probability
    rw [pow_succ _ 4,← mul_assoc,← mul_pow,inv_mul_cancel₀ lp.ne',one_pow,one_mul]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le rp)
  change (r:ℝ)*(log r*t) ≤ (r:ℝ)*4320
  calc
    _ ≤ (r:ℝ)*((1+log r)*t) := by gcongr; linarith
    _ = (r:ℝ)*p^4*t*(1+log r)^5 := by
      conv_lhs => rw [← prod]
      ring
    _ ≤ 12 * (360*(r:ℝ)) :=
      mul_le_mul good (compare rp) (pow_nonneg lp.le _) (by norm_num)
    _ = _ := by ring

end BabaiDiameter.LogLog.Packing.Orbit
