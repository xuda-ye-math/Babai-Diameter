import BabaiDiameter.LogLog.LowWindow

/-! Rank and volume estimates on both windows. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

structure Compression (x : Stage s) (t : ℝ) where
  d : ℕ
  M : x.f.Q → Matrix (Fin d) (Fin d) ℂ
  bound : (d:ℝ) ≤ 100001 + 200000*x.growth (exp t)/(Mother.k*log (X t))
  model : LocalModel (table x t) (1/(Q t)^9) M
  sep : Separated (table x t) (1/20000) M
  lift : Lifted (table x t) (1/(Q t)^5) M

theorem compression (h : Low x) (w : World s) (u : Span s t) :
    Nonempty (Compression x t) := by
  obtain ⟨d,M,b,m,p,l⟩ := u.model w h
  exact ⟨d,M,b,m,p,l⟩

theorem word_pos (x : Stage s) (a : ℝ) : 0 < ((ball x.A a).card:ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_ball ..⟩)

theorem growth_nonneg (x : Stage s) (a : ℝ) : 0 ≤ x.growth a :=
  log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp (word_pos x a)))

namespace Compression
variable (z : Compression x t)

theorem dp : 0 < (z.d:ℝ) := by
  have := z.model.dimension
  simpa using (Nat.cast_pos.mpr (Fintype.card_pos (α:=Fin z.d)) : 0 < (Fintype.card (Fin z.d):ℝ))

theorem dim (u : Span s t) : (z.d:ℝ) ≤ 100001+200000*x.growth (exp t) := by
  have a : 1 ≤ Mother.k*log (X t) := by
    linarith only [u.regime.parameter_bounds.1,u.regime.log_high]
  exact z.bound.trans (add_le_add le_rfl
    (div_le_self (mul_nonneg (by norm_num) (growth_nonneg x _)) a))

theorem size (h : Low x) (u : Span s t) : 3*(z.d:ℝ) ≤ (L t:ℝ)^2 := by
  have b : 10^7 ≤ (L t:ℝ) := by linarith only [u.lob]
  nlinarith only [z.dim u,u.coarse h,b,sq_nonneg ((L t:ℝ)-10^7)]

theorem logarithm (h : Low x) (u : Span s t) :
    log (2*(z.d:ℝ)) ≤ 10^7 + s.q*s.ℓ + t/s.ℓ := by
  have q : 1 ≤ x.b := s.J1.trans h.big
  have pp := h.bp
  have r : 1 ≤ (exp t)^(1/s.ℓ) :=
    one_le_rpow (one_le_exp u.pos.le) (one_div_nonneg.mpr s.ℓp.le)
  have le : 2*(z.d:ℝ) ≤ 10^7*(x.b*(exp t)^(1/s.ℓ)) := by
    linarith only [z.dim u,h.upper _ u.le_exp,one_le_mul_of_one_le_of_one_le q r]
  have a := log_le_log (mul_pos (by norm_num) z.dp) le
  rw [log_mul (by positivity) (mul_pos pp (rpow_pos_of_pos (exp_pos _) _)).ne',
    log_mul pp.ne' (rpow_pos_of_pos (exp_pos _) _).ne',log_rpow (exp_pos _),log_exp,
    one_div_mul_eq_div] at a
  rw [add_assoc]
  exact a.trans (add_le_add (log_le_self (by positivity)) (add_le_add h.bsize le_rfl))

set_option maxRecDepth 4096 in
theorem rank {z : Compression x s.J} (h : Low x) : (z.d:ℝ)*s.J ≤ 10^20*x.b := by
  have num := z.bound
  have ej : exp s.J = (s.R:ℝ) := exp_log s.Rp
  rw [ej] at num
  have p : 0 < Mother.k*log (X s.J) := by
    rw [Mother.k_eq]
    exact mul_pos (by positivity) ((div_pos s.Jp (by positivity)).trans_le (xl s.J))
  have base : s.J ≤ (Mother.k*log (X s.J))*10^10 := by
    rw [Mother.k_eq]
    linarith only [xl s.J]

  have step := mul_le_mul_of_nonneg_right base
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 200000) (growth_nonneg x s.R)) p.le)
  rw [mul_comm (_*10^10),← mul_assoc,div_mul_cancel₀ _ p.ne'] at step
  linarith only [mul_le_mul_of_nonneg_right num s.Jp.le,step,h.low,h.big,h.bp]

end Compression

theorem narrow (w : World s) : Span s s.J := by
  have b : 2*s.q^2 ≤ s.ℓ := by
    have a : 2 ≤ s.q^2 :=
      (show (2:ℝ) ≤ s.q by linarith only [s.large]).trans (le_self_pow₀ s.q1 (by decide))
    exact (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans (by
      rw [← pow_add]
      exact s.q4)
  refine ⟨w.large,le_rfl,s.Jhi.trans (le_trans ?_ s.ellZ)⟩
  rw [← mul_assoc, sq s.ℓ]
  exact mul_le_mul_of_nonneg_right b s.ℓp.le

end Low
end BabaiDiameter.LogLog
