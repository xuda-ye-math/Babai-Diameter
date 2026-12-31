import BabaiDiameter.LogLog.LowScale

/-! Exclusion supplies the escape and noncentrality tests required for
the window at each horizon, including the horizon selected by a factor. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

def table (x : Stage s) (t : ℝ) := ball x.A (extent t)

theorem bp (h : Low x) : 0 < x.b := s.Jp.trans_le h.big

theorem bsize (h : Low x) : log x.b ≤ s.q*s.ℓ := by
  apply (log_le_log h.bp h.small).trans
  rw [← s.log_bStar]
  have hn : log (log 2) ≤ 0 := log_nonpos (log_nonneg (by norm_num))
    (by linarith only [log_two_lt_d9])
  linarith only [hn]

namespace Span
variable (u : Span s t)
include u

theorem coarse (h : Low x) : x.growth (exp t) ≤ L t := by
  apply (h.upper _ u.le_exp).trans
  rw [← log_le_log_iff (mul_pos h.bp (rpow_pos_of_pos (exp_pos _) _)) (lp _),
    log_mul h.bp.ne' (rpow_pos_of_pos (exp_pos _) _).ne',log_rpow (exp_pos _),log_exp]
  rw [one_div_mul_eq_div]
  exact (add_le_add_left h.bsize _).trans u.low_log

theorem good (x : Stage s) : Admissible (table x t) :=
  (wordBalls x.A).admissible (zero_le_one.trans u.domain) (subset_ball u.domain) x.good.generates

theorem within_words (x : Stage s) :
    ball (table x t) ((Q t)^3000) ⊆ ball x.A (exp t) :=
  ((wordBalls x.A).words (zero_le_one.trans u.domain)
    (pow_nonneg (zero_le_one.trans u.q1) _) (A := table x t) (Finset.Subset.refl _)).trans
      (ball_mono u.scope)

theorem volume (x : Stage s) : Window.volume Mother.k (X t) (table x t) ≤ x.growth (exp t) :=
  log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_ball ..⟩))
    (Nat.cast_le.mpr (Finset.card_le_card (u.within_words x)))

theorem horizon (x : Stage s) :
    ball (table x t) ((Q t)^3000) ⊆ ball x.A (exp s.Z) :=
  (u.within_words x).trans (ball_mono (exp_le_exp.mpr u.high))

theorem model (w : World s) (h : Low x) :
    ∃ (d : ℕ) (M : x.f.Q → Matrix (Fin d) (Fin d) ℂ),
      (d:ℝ) ≤ 100001 + 200000*x.growth (exp t)/(Mother.k*log (X t)) ∧
      LocalModel (table x t) (1/(Q t)^9) M ∧ Separated (table x t) (1/20000) M ∧
      Lifted (table x t) (1/(Q t)^5) M := by
  have lo : 100 ≤ L t := Nat.cast_le (α:=ℝ) |>.mp (by push_cast; linarith only [u.lob])
  have sub := (ball_mono (S:=table x t) (pow_le_pow_right₀ u.q1
    (by decide : 2000 ≤ 3000))).trans (u.horizon x)
  have dom : ball (table x t) ((Q t)^3000) ⊆ x.f.V.sets ((s.P:ℝ)^30) :=
    (u.horizon x).trans (h.fit.trans
      (x.f.V.mono (s.short_le_six.trans (pow_le_pow_right₀ s.P1 (by decide)))))
  obtain ⟨d,M,dim,rest⟩ := Window.local_model u.regime Mother.tiny ⟨_,rfl⟩ lo u.pay
    (u.good x) ((u.volume x).trans (u.coarse h)) (u.ambient x) (by
      intro a _ na
      by_contra! incl
      have zero := w.normal x.f (normalClosure {a}) inferInstance
        (Or.inr (fun z hz => dom (incl z hz)))
      exact na (mem_bot.mp (zero.le (subset_normalClosure (Set.mem_singleton _)))))
    (fun a ha na b hb => h.central a (sub ha) na b (sub hb))
  have p := u.regime.parameter_positive
  exact ⟨d,M,dim.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (u.volume x) (by norm_num)) p.le)),rest⟩

end Span
end Low
end BabaiDiameter.LogLog
