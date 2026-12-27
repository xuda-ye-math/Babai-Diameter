import BabaiDiameter.Radial.Step
import BabaiDiameter.Radial.Paths
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Iterating the potential backwards gives a uniform small-ball estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix Real
variable {α I G : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype α]
  {μ : Law α} {f : α → I → ℂ} {p B s : ℝ}

theorem Step.iterate (h : Step μ f p B) (hp : 128 ≤ p) (hb : 1 ≤ B)
    (e : α → G) (U : UnitaryAction G I) (q : I → ℂ) (n : ℕ)
    (hs : 2^16*p^2*B^2 ≤ s) :
    ((sample μ n).ex fun x => potential (p/256) s (l2Norm (mart e U f x - q)^2)) ≤
      potential (p/256) (s+n) 0 := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero,add_zero,mart,Law.ex_const]
    apply potential_decreasing (by linarith) (zero_lt_one.trans_le (scale_control hp hb hs).1)
      le_rfl (sq_nonneg _)
  | succ n ih =>
    rw [ex_snoc,Nat.cast_succ,show s+(n+1:ℝ)=s+1+n by ring]
    refine le_trans ?_ (ih (s:=s+1) (by linarith))
    apply Law.ex_mono
    intro x
    simp only [mart_snoc,add_sub_right_comm]
    exact (h.rotate U (endpoint e x)).potential_le hp hb hs (mart e U f x - q)

omit [Fintype α] in
theorem event_lower (ν : Law α) {F : α → ℝ} {c : ℝ} (E : α → Prop)
    (nn : ∀ x, 0 ≤ F x) (lo : ∀ x, E x → c ≤ F x) :
    ν.pr E * c ≤ ν.ex F := by
  classical
  rw [Law.pr_eq,← Law.ex_mul_const]
  apply ν.ex_mono
  intro x
  split
  · next h => simpa only [one_mul] using lo x h
  · simpa only [zero_mul] using nn x

theorem Step.ball_probability (h : Step μ f p B) (hp : 128 ≤ p) (hb : 1 ≤ B)
    (e : α → G) (U : UnitaryAction G I) (q : I → ℂ) (n : ℕ)
    (hs : 2^16*p^2*B^2 ≤ s) (T : ℝ) :
    (sample μ n).pr (fun x => l2Norm (mart e U f x - q)^2 ≤ T) * potential (p/256) s T ≤
      potential (p/256) (s+n) 0 := by
  refine le_trans (event_lower _ _ (fun x => (potential_pos _ _ _).le) ?_)
    (h.iterate hp hb e U q n hs)
  intro x hx
  exact potential_decreasing (by linarith) (zero_lt_one.trans_le (scale_control hp hb hs).1)
    (sq_nonneg _) hx

theorem ratio_bound {M T : ℝ} (hp : 0 < p) (sp : 0 < s) (ms : M = 16*s)
    (tp : 0 ≤ T) (ts : T ≤ s/100) :
    potential (p/256) (s+M) 0 ≤ exp (-(p/100)) * potential (p/256) s T := by
  have l : (27:ℝ)/10 ≤ log 17 := by
    have h := log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num : (2:ℝ)^4 ≤ 17)
    rw [log_pow] at h
    norm_num at h
    linarith only [h,log_two_gt_d9]
  have u : log (1+T/s) ≤ 1/100 := by
    have t : T/s ≤ 1/100 := (div_le_iff₀ sp).mpr (by linarith)
    linarith only [t,log_le_sub_one_of_pos (by positivity : 0 < 1+T/s)]
  unfold potential
  rw [← exp_add,exp_le_exp,add_zero,ms,show s+16*s=17*s by ring,
    show s+T=s*(1+T/s) by field_simp,log_mul (by norm_num : (17:ℝ) ≠ 0) sp.ne',
    log_mul sp.ne' (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l hp.le,mul_le_mul_of_nonneg_left u hp.le,hp]

theorem Step.hitting (h : Step μ f p B) (hp : 128 ≤ p) (hb : 1 ≤ B)
    (e : α → G) (U : UnitaryAction G I) (q : I → ℂ) (n : ℕ)
    (hs : 2^16*p^2*B^2 ≤ (n:ℝ)/16) {T : ℝ} (tp : 0 ≤ T) (ts : T ≤ (n:ℝ)/1600) :
    (sample μ n).pr (fun x => l2Norm (mart e U f x - q)^2 ≤ T) ≤ exp (-(p/100)) := by
  apply le_of_mul_le_mul_right _ (potential_pos (p/256) ((n:ℝ)/16) T)
  apply le_trans (h.ball_probability hp hb e U q n hs T)
  exact ratio_bound (by linarith) (zero_lt_one.trans_le (scale_control hp hb hs).1)
    (by ring) tp (by linarith)

end BabaiDiameter.Radial
