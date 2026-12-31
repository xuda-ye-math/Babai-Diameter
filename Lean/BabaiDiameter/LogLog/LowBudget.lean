import BabaiDiameter.LogLog.LowLoss

/-! Quantitative margins between the entropy of the alphabet,
the logarithmic size of its model, and the loss on a small subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

variable {w : World s} {r : Rates s} {M : ℝ}

def weight (x : Stage s) := log x.b

theorem large (h : Low x) : s.q^4 ≤ weight x := by
  have a := (le_mul_of_one_le_left s.ℓp.le (one_le_pow₀ s.q1 (n:=2))).trans s.Jlo
  exact s.slow_log.trans (log_le_log s.ℓp (a.trans h.big))

theorem qweight (h : Low x) : s.q ≤ weight x :=
  (le_self_pow₀ s.q1 (by decide)).trans h.large

theorem wpos (h : Low x) : 0 < weight x := s.qp.trans_le h.qweight

theorem whigh (h : Low x) (w : World s) : 10^600 ≤ weight x := w.large.trans h.qweight

theorem wbig (h : Low x) (w : World s) : 10^200 ≤ weight x :=
  (pow_le_pow_right₀ (by norm_num) (by decide)).trans (h.whigh w)

theorem wexp (h : Low x) : exp (weight x) = x.b := exp_log h.bp

theorem wtwo (h : Low x) : 2 ≤ weight x := by linarith only [h.qweight,s.large]

theorem wpower (h : Low x) (i : ℕ) (le : i ≤ 100) (w : World s) :
    weight x^i ≤ x.b := by
  rw [← h.wexp]
  apply pow_le_exp_of_large
  have a : (i+1).factorial ≤ (101:ℕ).factorial := Nat.factorial_le (by omega)
  apply (Nat.cast_le.mpr a).trans
  exact (by norm_num [Nat.factorial] : ((101:ℕ).factorial:ℝ) ≤ 10^200).trans (h.wbig w)

theorem margin (h : Low x) (r : Rates s) :
    10^70*r.A^2*weight x ≤ s.J := by
  have a : 10^70*r.A^2 ≤ s.q := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 10) (by decide)) (sq_nonneg _)).trans (factor_room r)
  apply le_trans _ s.Jlo
  rw [sq s.q,mul_assoc s.q]
  exact mul_le_mul a h.bsize h.wpos.le s.qp.le

namespace Lens
variable {a : ℝ} (l : Lens x a)
abbrev dim := (Fintype.card l.I:ℝ)

theorem dp : 0 < l.dim := by
  have := l.chart.model.dimension
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem base (h : Low x) (r : Rates s) :
    10^40*r.A^2*weight x*l.dim ≤ x.b := by
  have b := mul_le_mul_of_nonneg_right (h.margin r) l.dp.le
  linarith only [l.rank,b,h.bp]

theorem dim_le (h : Low x) (r : Rates s) : l.dim ≤ x.b := by
  have a : 1 ≤ 10^40*r.A^2*weight x :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ r.one))
      (s.q1.trans h.qweight)
  exact (le_mul_of_one_le_left l.dp.le a).trans (l.base h r)

theorem dim_log (h : Low x) (r : Rates s) :
    log (2*l.dim) ≤ 2*weight x := by
  have e := log_le_log l.dp (l.dim_le h r)
  rw [log_mul (by norm_num) l.dp.ne']
  change log l.dim ≤ weight x at e
  linarith only [e,h.wtwo,log_two_lt_d9]

theorem lower (gap : l.Strong) (big : 2 ≤ l.dim/10^242) :
    Detection.Lower (wordBalls x.A) l.b (Y s.J) l.N (l.dim/10^242) := by
  refine ⟨big,?_⟩
  intro y hy ny
  have up := l.chart.mono hy (by decide : 200 ≤ 300)
  have u := l.chart.model.unitary y up
  have t := Complex.re_le_norm (l.N y).trace
  have v := gap y up ny
  rw [frobeniusNorm_sub_sq,frobeniusNorm_one,sq_sqrt (Nat.cast_nonneg _),
    frobeniusNorm_sq_eq_re_trace,show (l.N y)ᴴ*l.N y = 1 from u.1,
    trace_one,RCLike.natCast_re,Matrix.mul_one,trace_conjTranspose]
  simp only [RCLike.re_to_complex,Complex.star_def,Complex.conj_re]
  unfold dim at big ⊢
  linarith only [t,v,big]

set_option maxRecDepth 8192 in
theorem sharper (p : Funds w r) (h : Low x) (gap : l.Strong) {H : ℝ}
    (lo : H ≤ 30000*w.e.C*l.dim)
    (hi : ∀ b : ℝ, Detection.Lower (wordBalls x.A) l.b (Y s.J) l.N b →
      H*b ≤ 30000*w.e.C*l.dim*log (2*l.dim)^2) :
    H ≤ 10^250*r.A*weight x^2 := by
  have a : 1 ≤ l.dim := Nat.one_le_cast.mpr (Nat.cast_pos.mp l.dp)
  have z := zero_le_one.trans w.e.large
  have wp := h.wpos
  have ap := r.pos
  by_cases big : 2 ≤ l.dim/10^242
  · have be := hi _ (l.lower gap big)
    have le := pow_le_pow_left₀ (log_nonneg (by linarith only [a] : 1 ≤ 2*l.dim))
      (l.dim_log h r) 2
    have low := mul_le_mul p.degree le (sq_nonneg _) ap.le
    apply le_of_mul_le_mul_right _ l.dp
    linarith only [be,mul_le_mul_of_nonneg_right low l.dp.le,mul_pos
      (mul_pos ap (sq_pos_of_pos wp)) l.dp]
  · have c := mul_le_mul p.degree (by linarith only [not_le.mp big] : l.dim ≤ 2*10^242)
      l.dp.le ap.le
    linarith only [lo,c,mul_le_mul_of_nonneg_left
      (one_le_pow₀ (s.q1.trans h.qweight) (n:=2)) ap.le,ap]

end Lens
end Low
end BabaiDiameter.LogLog
