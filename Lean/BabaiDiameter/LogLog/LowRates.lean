import BabaiDiameter.LogLog.LowBudget

/-! The ordinary loss is a small fraction of the original entropy.
With an absolute trace gap it is small on the scale of the selected centralizer. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

variable {w : World s} {r : Rates s} {M : ℝ}

namespace Lens
variable {a : ℝ} (l : Lens x a) {E : Finset x.f.Q}

theorem control (h : Low x) (r : Rates s) :
    10^40*r.A*weight x*l.dim ≤ x.b := by
  have b := mul_le_mul_of_nonneg_right (le_self_pow₀ r.one (by decide : 2 ≠ 0))
    (mul_nonneg h.wpos.le l.dp.le)
  linarith only [b,l.base h r]

theorem half (h : Low x) (r : Rates s) :
    10^40*r.A*l.dim ≤ x.b := by
  have m := mul_le_mul_of_nonneg_right (s.q1.trans h.qweight)
    (mul_nonneg r.pos.le l.dp.le)
  linarith only [m,l.control h r]

theorem log_charge (h : Low x) (p : Funds w r) {H : ℝ} (nn : 0 ≤ H)
    (le : H ≤ 30000*w.e.C*l.dim) :
    log (2+H) ≤ 2*weight x := by
  have a := mul_le_mul_of_nonneg_right p.degree l.dp.le
  have b : 2 ≤ x.b := by linarith only [h.big,(narrow w).land]
  have u : 2+H ≤ 2*x.b := by linarith only [a,b,le,l.half h r,nn]
  apply (log_le_log (by positivity) u).trans
  rw [log_mul (by norm_num) h.bp.ne']
  change log 2 + weight x ≤ _
  linarith only [h.wtwo,log_two_lt_d9]

theorem estimate (h : Low x) (p : Funds w r) {H : ℝ} (nn : 0 ≤ H)
    (le : H ≤ 30000*w.e.C*l.dim) :
    (1+3*(w.e.b:ℝ))*1000*H*log (2+H) ≤ 8000*r.A*H*weight x := by
  have a := l.log_charge h p nn le
  have b := r.pos
  have t := log_nonneg (by linarith only [nn] : 1 ≤ 2+H)
  have k := mul_le_mul
    (by linarith only [p.outer,r.one] : (1+3*(w.e.b:ℝ))*1000 ≤ 4000*r.A)
    a t (by positivity)
  linarith only [mul_le_mul_of_nonneg_right k nn]

include l in
theorem weak (h : Low x) (p : Funds w r) (sub : E ⊆ ball x.A a) (ne : E.Nonempty)
    (sm : Small s.B (closure (Depth.diff E:Set x.f.Q))) :
    log (E.card:ℝ) ≤ x.b/10 := by
  obtain ⟨H,nn,le,_,loss⟩ := l.loss p h sub ne sm
  have t := l.estimate h p nn le
  have c : H ≤ 30000*r.A*l.dim := le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.degree (by norm_num)) l.dp.le)
  have low := mul_le_mul_of_nonneg_right r.one l.dp.le
  linarith only [t,loss,l.base h r,l.half h r,low,h.bp,
    mul_le_mul_of_nonneg_right c (mul_nonneg r.pos.le h.wpos.le)]

theorem strong (h : Low x) (p : Funds w r) (gap : l.Strong)
    (sub : E ⊆ ball x.A a) (ne : E.Nonempty)
    (sm : Small s.B (closure (Depth.diff E:Set x.f.Q))) :
    log (E.card:ℝ)*(10^6*r.A*weight x) ≤ x.b := by
  obtain ⟨H,nn,le,stop,loss⟩ := l.loss p h sub ne sm
  have a := l.sharper p h gap le stop
  have t := loss.trans (add_le_add le_rfl (l.estimate h p nn le))
  have b := r.Aq.trans h.qweight
  have wp := h.wpos
  have ap := r.pos
  have u : H ≤ weight x^4 := by
    apply a.trans
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul ((r.big (by decide : 250 ≤ 600)).trans b)
      b ap.le wp.le).trans_eq (sq _).symm) (sq_nonneg _)
  have c : 10^12*r.A^2*weight x^2*H ≤ x.b := by
    apply le_trans _ (h.wpower 9 (by decide) w)
    have k : 10^12 ≤ weight x := (r.big (by decide)).trans b
    rw [show weight x^9 = weight x * weight x^2 * weight x^2 * weight x^4 by ring]
    gcongr
  linarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ 10^6*r.A*weight x),
    c,l.control h r,h.bp]

end Lens
end Low
end BabaiDiameter.LogLog
