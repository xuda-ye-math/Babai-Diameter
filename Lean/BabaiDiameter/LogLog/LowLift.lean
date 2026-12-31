import BabaiDiameter.LogLog.LowChart
import BabaiDiameter.LogLog.WideLift

/-! Fixed costs and the first, possibly wider, window for lifting the socle. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

def n (e : Estimates) := (wide_lift e).choose

structure Funds (w : World s) (r : Rates s) : Prop where
  lift : (n w.e:ℝ) ≤ r.A
  gap : gapCost ≤ r.A
  degree : w.e.C ≤ r.A
  outer : (w.e.b:ℝ) ≤ r.A

theorem Span.inside_depth (u : Span s t) (h : Low x) (J : Subgroup x.f.Q) [Fintype J]
    {K : Subgroup J} [Group.IsSolvable K]
    (ctl : Controlled ((wordBalls x.A).restrict J) (3*reach t) K) :
    term K (depth t) = ⊥ := by
  have : Group.IsSolvable (K.map J.subtype) :=
    Group.isSolvable_of_surjective (J.subtype.subgroupMap_surjective K)
  rw [← map_eq_bot_iff_of_injective _ J.subtype_injective, Layers.map]
  exact u.short_depth h _ (Retention.outside ctl)

def volume (s : Scales) := s.ℓ^10*s.W^2

def toll (M : ℝ) := gapCost * M^(7/20:ℝ)

def width (s : Scales) (M : ℝ) := 10^230*(s.J + toll M)

theorem toll_nn {M : ℝ} (p : 0 ≤ M) : 0 ≤ toll M :=
  mul_nonneg gapCost_pos.le (rpow_nonneg p _)

theorem vbig : 2 ≤ volume s := by
  exact (le_trans (by linarith only [s.ℓ_large] : 2 ≤ s.ℓ)
    (le_self_pow₀ s.ℓ1 (by decide : 10 ≠ 0))).trans
    (le_mul_of_one_le_right (pow_nonneg s.ℓp.le _) (one_le_pow₀ s.W1))

theorem vlog : log (volume s) ≤ 12*s.ℓ := by
  unfold volume
  rw [log_mul (pow_pos s.ℓp _).ne' (pow_pos s.Wp _).ne',log_pow,log_pow,s.logW]
  push_cast
  linarith only [log_le_self s.ℓp.le]

variable {w : World s} {r : Rates s} {M : ℝ}

theorem Funds.large (p : Funds w r) (pos : 0 ≤ M) (upper : M ≤ volume s) :
    toll M ≤ s.ℓ^11*s.W^(7/10:ℝ) := by
  refine (mul_le_mul (p.gap.trans (r.Aq.trans s.q_le))
    (rpow_le_rpow pos upper (by norm_num : (0:ℝ) ≤ 7/20)) (rpow_nonneg pos _) s.ℓp.le).trans ?_
  unfold volume
  rw [mul_rpow (pow_nonneg s.ℓp.le _) (sq_nonneg _),
    ← rpow_natCast_mul s.Wp.le,show (↑(2:ℕ):ℝ)*(7/20)=7/10 by norm_num,← mul_assoc,pow_succ' _ 10]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_self_of_one_le (one_le_pow₀ s.ℓ1) (by norm_num)) s.ℓp.le)
      (rpow_nonneg s.Wp.le _)

theorem Funds.span (p : Funds w r) (pos : 0 ≤ M) (upper : M ≤ volume s) :
    Span s (width s M) := by
  have lo := (narrow w).large
  have q : 10^250 ≤ s.q := (r.big (by decide)).trans r.Aq
  refine ⟨lo,by unfold width; linarith only [s.Jp,toll_nn pos],?_⟩
  have ha : 2*s.q^2 ≤ s.ℓ := by
    apply le_trans _ s.q4
    rw [show (4:ℕ)=2+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by linarith only [q] : 2 ≤ s.q).trans (le_self_pow₀ s.q1 (by decide))) (sq_nonneg _)
  have j : s.J ≤ s.ℓ^11*s.W^(7/10:ℝ) :=
    s.Jhi.trans (by
      rw [← mul_assoc]
      apply mul_le_mul (le_trans ha (le_self_pow₀ s.ℓ1 (by decide : 11 ≠ 0))) _ s.ℓp.le
        (pow_nonneg s.ℓp.le _)
      exact (by
        have a := s.W_root (by decide : 1*2 ≤ 1000) (by decide)
        rw [pow_one] at a
        exact a.trans (rpow_le_rpow_of_exponent_le s.W1 (by norm_num))))
  unfold width
  calc
    _ ≤ (2*10^230)*(s.ℓ^11*s.W^(7/10:ℝ)) := by linarith only [j,p.large pos upper]
    _ ≤ s.ℓ^12*s.W^(7/10:ℝ) := by
      rw [← mul_assoc,pow_succ' s.ℓ 11]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [q,s.q_le]) (pow_nonneg s.ℓp.le _))
        (rpow_nonneg s.Wp.le _)
    _ ≤ s.W^(1/(4:ℝ))*s.W^(7/10:ℝ) := by
      have a := s.W_root (by decide : 12*4 ≤ 1000) (by decide)
      push_cast at a
      exact mul_le_mul_of_nonneg_right a (rpow_nonneg s.Wp.le _)
    _ = s.Z := by rw [← rpow_add s.Wp,show (1:ℝ)/4+7/10=0.95 by norm_num]; rfl

theorem factor_room (r : Rates s) :
    10^490*r.A^2 ≤ s.q := by
  refine le_trans ?_ r.huge
  rw [show (10:ℕ)=8+2 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right
    ((r.big (by decide : 490 ≤ 600)).trans (le_self_pow₀ r.one (by decide))) (sq_nonneg _)

theorem Funds.poly (p : Funds w r) :
    10^240*((n w.e:ℝ)*log (volume s)) ≤ s.J := by
  have a : 10^250*r.A ≤ s.q :=
    (mul_le_mul ((r.big (by decide : 250 ≤ 600)).trans
      (le_self_pow₀ r.one (by decide : 8 ≠ 0)))
      (le_self_pow₀ r.one (by decide : 2 ≠ 0)) r.pos.le
        (pow_nonneg r.pos.le _)).trans (by rw [← pow_add]; exact r.huge)
  have lt : 10^240*(n w.e:ℝ)*12 ≤ s.q^2 := by
    apply le_trans _ (a.trans (le_self_pow₀ s.q1 (by decide)))
    linarith only [p.lift,r.pos]
  linarith only [mul_le_mul_of_nonneg_left (vlog (s:=s)) (Nat.cast_nonneg (n w.e)),
    mul_le_mul_of_nonneg_right lt s.ℓp.le,s.Jlo]

theorem Funds.start (p : Funds w r) (pos : 0 ≤ M) {a : ℝ} (ap : 0 < a) (fit : a ≤ s.R) :
    a*(volume s)^n w.e*exp (toll M) ≤ L (width s M) := by
  have z : 0 < volume s := by linarith only [vbig (s:=s)]
  rw [← log_le_log_iff (by positivity) (lp _),
    log_mul (by positivity) (by positivity),log_mul ap.ne' (by positivity),log_pow,log_exp]
  apply le_trans _ (ll _)
  have le : log a ≤ s.J := log_le_log ap fit
  unfold width
  linarith only [le,p.poly,toll_nn pos,s.Jp]

end Low
end BabaiDiameter.LogLog
