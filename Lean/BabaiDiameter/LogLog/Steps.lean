import BabaiDiameter.LogLog.Room

/-! The numerical alternatives for an actual transition. A charge occurs
precisely at a strict transition, including the subgroup-certificate case. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Scales
open Real
variable (s : Scales)

theorem level_le (x : Reading) (hb : x.b ≤ s.a.X) : x.level ≤ 2*s.W := by
  have k : - log (log 2) ≤ 1 := by
    rw [← log_inv]
    have lo : (0.5:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    have hi : (log 2)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    exact (log_le_log (inv_pos.mpr (by linarith)) hi).trans (by linarith [log_two_lt_d9])
  have w : log s.a.X + 1 ≤ s.W := bits_lower s.a.x_ge
  unfold Reading.level
  linarith only [w,k,log_le_log x.bp hb,s.W1]

inductive Action (M : ℝ) (x y : Reading) : ℝ → Prop
  | enlarge (small : x.b < s.J) (big : s.J ≤ y.b) (t : y.r ≤ x.r * s.R) : Action M x y 0
  | jump (big : s.J ≤ x.b) (t : y.r ≤ x.r * (s.R : ℝ)^1201)
      (gain : 1.001*x.b ≤ y.b) : Action M x y 0
  | grow (big : s.J ≤ x.b) (t : x.r * s.R ≤ y.r)
      (gain : x.b * (y.r / x.r) ^ (1 / s.ℓ) ≤ y.b) : Action M x y 0
  | halve (small : x.b ≤ s.bStar) (half : 2*y.w ≤ x.w)
      (t : log (y.r / x.r) ≤ 2*s.Z) : Action M x y 0
  | strict (t : y.r ≤ x.r * (s.R : ℝ)^1201) : Action M x y (1 + x.loss y)
  | contract (b : x.b ≤ 2*M*y.b) (t : y.r ≤ x.r * (s.R : ℝ)^(1/3-(s.m:ℝ))) :
      Action M x y 0

private theorem log_step {x y : Reading} {t : ℝ} (h : y.r ≤ x.r * t) :
    log y.r - log x.r ≤ log t := by
  rw [← log_div y.rp.ne' x.rp.ne']
  exact log_le_log (div_pos y.rp x.rp) ((div_le_iff₀' x.rp).mpr h)

theorem Action.pays {s : Scales} {M c : ℝ} {x y : Reading}
    (h : s.Action M x y c) (mp : 0 < M) (hi : log M ≤ 2*s.ℓ) (wr : y.w ≤ x.w) :
    s.gauge.Pays x y c := by
  have short (t : y.r ≤ x.r * (s.R : ℝ)^1201) : log y.r - log x.r ≤ 1201*s.J := by
    have v := log_step (x:=x) (y:=y) t
    rw [log_pow] at v
    push_cast at v
    exact v
  cases h with
  | enlarge small big t => exact s.gauge.enlargement x y small big wr (log_step (x:=x) (y:=y) t)
  | jump big t gain => exact s.gauge.fixed_growth x y big wr (short t) gain
  | grow big t gain =>
    apply s.gauge.variable_growth x y big wr _ s.ℓp s.ℓ_le_J gain
    rw [← log_div y.rp.ne' x.rp.ne']
    exact log_le_log s.Rp ((le_div_iff₀' x.rp).mpr t)
  | halve small half t =>
    rw [log_div y.rp.ne' x.rp.ne'] at t
    apply s.gauge.reduce_width x y half _ t s.covers_drop
    exact (sub_le_sub (log_le_log x.bp small) le_rfl).trans_eq s.log_bStar
  | strict t => exact s.gauge.strict x y wr (short t)
  | contract b t =>
    apply s.gauge.contraction x y (z:=log (2*M)) wr
    · rw [← log_div x.bp.ne' y.bp.ne']
      exact log_le_log (div_pos x.bp y.bp) ((div_le_iff₀ y.bp).mpr b)
    · have v := log_step (x:=x) (y:=y) t
      rw [log_rpow s.Rp] at v
      change log y.r - log x.r ≤ (1/3-(s.m:ℝ))*s.J at v
      linarith only [v,s.contract_pay mp hi]

theorem impossible {α : Type*} (p : Process α)
    (pu : p.U = s.U) (pp : p.P = s.P) {M : ℝ} (mp : 0 < M) (hi : log M ≤ 2*s.ℓ)
    (init : (p.read p.start).r = 1) (center : (p.read p.start).δ = 0)
    (width : (p.read p.start).w ≤ M)
    (size : ∀ x, (p.read x).b ≤ s.a.X)
    (step : ∀ x y a, p.next x y a →
      (p.read y).w ≤ (p.read x).w ∧
      (p.read y).δ ≤ (p.read x).δ + (p.read x).r * s.U ∧
      s.Action M (p.read x) (p.read y) a)
    (total : ∀ n x c, p.Prefix n x c → c ≤ s.q*s.W)
    (floor : ∀ x, (p.read x).Ready p.U p.P → - (s.a.X : ℝ) ≤ log (p.read x).r)
    (advance : ∀ x, (p.read x).Ready p.U p.P → ∃ y a, p.next x y a) : False := by
  have budget : p.Budget s.gauge M (2*s.W) (s.q*s.W) s.H := by
    refine ⟨init,center,width,fun x => s.level_le _ (size x),?_,?_,total,s.price_cap hi le_rfl,
      pu.symm ▸ s.U1,s.Hp.le,?_⟩
    · intro x y a h
      exact (step x y a h).2.2.pays mp hi (step x y a h).1
    · intro x y a h
      rw [pu]
      exact (step x y a h).2.1
    · rw [pu,pp]
      exact s.room
  exact budget.terminates floor advance

end BabaiDiameter.LogLog.Scales
