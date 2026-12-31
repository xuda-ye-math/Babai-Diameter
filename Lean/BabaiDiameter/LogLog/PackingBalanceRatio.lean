import BabaiDiameter.LogLog.PackingPrediction

/-! A gap for the sum of reciprocal ratios, allowing losses in both terms. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

def Near (h u v : ℝ) := u ≤ (1+h)*v ∧ v ≤ (1+h)*u

variable {u v h : ℝ}

private theorem far (up : 0 < u) (vp : 0 < v) (hp : 0 ≤ h) (hs : h ≤ 1)
    (gt : (1+h)*v < u) : 2 + h^2/2 ≤ u/v + v/u := by
  have aux : h*v ≤ u-v := by linarith only [gt]
  have aux' : h*u ≤ 2*(u-v) := by
    have m := mul_le_mul_of_nonneg_right hs (le_trans (mul_nonneg hp vp.le) aux)
    linarith only [aux,m]
  have m := mul_le_mul aux aux' (mul_nonneg hp up.le) (le_trans (mul_nonneg hp vp.le) aux)
  apply le_of_mul_le_mul_right _ (mul_pos up vp)
  rw [add_mul _ (v/u),mul_comm u v,← mul_assoc (u/v),div_mul_cancel₀ _ vp.ne']
  rw [mul_comm v u,← mul_assoc (v/u),div_mul_cancel₀ _ up.ne']
  linarith only [m]

theorem gap (up : 0 < u) (vp : 0 < v) (hp : 0 ≤ h) (hs : h ≤ 1) :
    2 + h^2/2 * (if ¬ Near h u v then 1 else 0) ≤ u/v + v/u := by
  by_cases e : Near h u v
  · simp only [e,not_true_eq_false,↓reduceIte,mul_zero,add_zero]
    apply le_of_mul_le_mul_right _ (mul_pos up vp)
    rw [add_mul _ (v/u),mul_comm u v,← mul_assoc (u/v),div_mul_cancel₀ _ vp.ne']
    rw [mul_comm v u,← mul_assoc (v/u),div_mul_cancel₀ _ up.ne']
    linarith only [sq_nonneg (u-v)]
  · rw [ite_eq_left e,mul_one]
    rcases not_and_or.mp e with e|e
    · exact far up vp hp hs (not_le.mp e)
    · rw [add_comm (u/v)]
      exact far vp up hp hs (not_le.mp e)

theorem gap_loss {x y T A B δ : ℝ} (up : 0 < u) (vp : 0 < v)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (ts : T ≤ 3) (dp : 0 ≤ δ)
    (bound : T ≤ u/v + v/u) (left : (u/v)*(1-y) ≤ (1+δ)*A)
    (right : (v/u)*(1-x) ≤ B) (ap : 0 ≤ A) (bp : 0 ≤ B) :
    T ≤ (1+δ)*(A+B) + 3*(x+y) := by
  have db := mul_nonneg dp bp
  by_cases xy : 0 ≤ 1-x-y
  · have aux := mul_le_mul_of_nonneg_right bound xy
    have e := mul_le_mul_of_nonneg_right ts (add_nonneg xp yp)
    have l := mul_nonneg (div_pos up vp).le xp
    have r := mul_nonneg (div_pos vp up).le yp
    linarith only [left,right,aux,e,l,r,db]
  · have ab := mul_nonneg (add_nonneg zero_le_one dp) (add_nonneg ap bp)
    linarith only [xy,ts,ab]

end BabaiDiameter.LogLog.Packing.Balance
