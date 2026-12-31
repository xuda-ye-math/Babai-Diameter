import BabaiDiameter.LogLog.LowAlternative
import BabaiDiameter.LogLog.PowerRange

/-! The same local model is accurate on every rescaled ball inside the chosen interval. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}
variable {w : World s} {r : Rates s} {M : ℝ}
open Screen

theorem below (h : Low x) : weight x ≤ s.P := by
  apply h.bsize.trans
  apply le_trans _ s.W_le_P
  exact ((mul_le_mul_of_nonneg_right s.q_le s.ℓp.le).trans_eq (sq _).symm).trans
    (s.ℓpow (by decide))

theorem basic (x : Stage s) {a : ℝ} (one : 1 ≤ a) : x.b ≤ x.growth a :=
  log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,x.good.unit⟩))
    (Nat.cast_le.mpr (Finset.card_le_card (subset_ball one)))

theorem weight_bound (h : Low x) (u : Span s s.J) : weight x ≤ log (Y s.J) :=
  h.bsize.trans ((le_add_of_nonneg_right (div_nonneg s.Jp.le s.ℓp.le)).trans
    (u.low_log.trans (log_le_log (lp _) u.LY)))

namespace Success
variable (z : Success x)
include z

theorem fits (u : Span s s.J) {a : ℝ} (endpt : a ≤ (L s.J:ℝ)) :
    ball x.A a ⊆ ball x.A (z.l.b*(Y s.J)^300) := by
  rw [z.wide,← pow_add]
  exact ball_mono ((endpt.trans u.LY).trans (le_self_pow₀ u.y1 (by decide)))

set_option maxRecDepth 8192 in
theorem apply_at (h : Low x) (u : Span s s.J)
    {a R v : ℝ} (ap : 0 < a) (rp : 2 ≤ R) (le : R*a ≤ (L s.J:ℝ)) (b : ℝ)
    (vp : 0 < v) (vw : v ≤ weight x) :
    let V := (wordBalls x.A).dilate ap.le
    Model (V.sets R) (exp (-(50*v))) b z.l.N ∧ Gap (V.sets 2) (1/10^244) z.l.N := by
  intro V
  have p : 0 < Y s.J := (lp _).trans_le u.LY
  have q : 0 < R := by linarith only [rp]
  have mem : V.sets R ⊆ ball x.A (z.l.b*(Y s.J)^300) := z.fits u le
  have prec : Diagonal.tiny (Y s.J) 1000 ≤ exp (-(50*v)) := by
    rw [Diagonal.tiny,exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← log_le_log_iff (exp_pos _) (pow_pos p _),log_exp,log_pow]
    push_cast
    linarith only [vw.trans (h.weight_bound u),vp]
  have small : exp (-(50*v)) ≤ 3 :=
    (exp_le_one_iff.mpr (by linarith only [vp])).trans (by norm_num)
  exact ⟨Model.of_local (z.l.chart.model.restrict mem (V.one q.le) (fun _ hy => V.inv hy)
    le_rfl) prec (prec.trans small),z.gap.mono ((V.mono rp).trans mem)
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide)))⟩

end Success
end Low
end BabaiDiameter.LogLog
