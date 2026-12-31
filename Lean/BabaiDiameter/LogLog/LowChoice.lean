import BabaiDiameter.LogLog.LowScreen

/-! Detecting a large centralizer and bounding the loss of its table. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}
variable {w : World s} {r : Rates s} {M : ℝ}
open Screen Powers
variable {a b c g : ℝ} {k : ℕ}

theorem one_weight (h : Low x) : 1 ≤ weight x := s.q1.trans h.qweight

theorem ample (h : Low x) (r : Rates s) : r.d.K ≤ weight x := by
  linarith only [r.ka,r.Aq.trans h.qweight,r.d.large]

theorem increment (h : Low x) (w : World s) :
    x.b/√(weight x) ≤ x.b/1000 := by
  refine div_le_div_of_nonneg_left h.bp.le (by norm_num) (le_sqrt_of_sq_le ?_)
  linarith only [h.wbig w]

theorem detect (h : Low x) (w : World s) (r : Rates s) (z : Success x)
    (one : 1 ≤ a) (fit : weight x^10*a ≤ (L s.J:ℝ))
    (slow : x.growth (weight x^10*a) ≤ x.growth a+x.b/√(weight x))
    (best : Thin (wordBalls x.A) (weight x^10*a) g) :
    x.b/(r.A*weight x) ≤ g := by
  let v := weight x
  have vp : 0 < v := h.wpos
  have v1 : 1 ≤ v := h.one_weight
  have vv : 2 ≤ v^10 := h.wtwo.trans (le_self_pow₀ v1 (by decide))
  have at1 : 0 < a := zero_lt_one.trans_le one
  let B := (wordBalls x.A).dilate at1.le
  have base := basic x one
  have first : log ((B.sets 1).card:ℝ) = x.growth a := by
    change x.growth (1*a) = _
    rw [one_mul]

  have init : r.d.K*v^2 ≤ x.growth a := by
    apply le_trans _ ((h.wpower 3 (by decide) w).trans base)
    rw [pow_succ' (weight x) 2]
    exact mul_le_mul_of_nonneg_right (h.ample r) (sq_nonneg _)
  have top : log ((B.sets (v^10)).card:ℝ) ≤ x.growth a+x.growth a/1000 :=
    slow.trans (add_le_add le_rfl ((h.increment w).trans
      (div_le_div_of_nonneg_right base (by norm_num))))
  obtain ⟨q⟩ := r.d.choose (h.ample r) init first (pow_le_pow_right₀ v1 (by decide)) top
  have := z.l.chart.model.dimension
  obtain ⟨m,gap⟩ := z.apply_at h (narrow w) at1 vv fit (z.l.dim⁻¹*r.d.factorBound) h.wpos le_rfl
  have dim : z.l.dim ≤ exp (weight x) := (z.l.dim_le h r).trans_eq h.wexp.symm
  have reach : 2*v^3 ≤ v^10 := by
    apply (mul_le_mul_of_nonneg_right h.wtwo (pow_nonneg vp.le _)).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ v1 (by decide)
  obtain ⟨y,hy,ny,low,_⟩ := q.retained m gap dim reach
  apply le_trans _ (low.le.trans (best y (B.mono vv hy) ny))
  exact div_le_div₀ (h.bp.le.trans base) base (mul_pos (Ticket.kpos (r:=r)) vp)
    (mul_le_mul_of_nonneg_right (by linarith only [r.ka,r.d.large]) vp.le)

theorem retain (h : Low x) (p : Funds w r) (z : Success x)
    {y : x.f.Q} (fit : a ≤ (L s.J:ℝ))
    (low : x.b/(r.A*weight x) ≤ center (wordBalls x.A) a y) :
    Retains s.B (intersection (wordBalls x.A) a y) (center (wordBalls x.A) a y/2) := by
  intro E sub ne sm
  have cost := z.l.strong h p z.gap
    ((sub.trans (Finset.filter_subset _ _)).trans (ball_mono fit)) ne sm
  have pos := mul_pos r.pos h.wpos
  have bd := (div_le_iff₀ pos).mp low
  change _ + _ ≤ center (wordBalls x.A) a y
  apply le_of_mul_le_mul_right _ pos
  linarith only [cost,bd,h.bp]

end Low
end BabaiDiameter.LogLog
