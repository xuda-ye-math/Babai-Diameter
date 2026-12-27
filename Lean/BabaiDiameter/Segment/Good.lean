import BabaiDiameter.Segment.Errors

/-! A simultaneous good event for word length, displacement and approximation. -/
set_option autoImplicit false
namespace BabaiDiameter.CutData
open Matrix Real Radial
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)
open Vtlean.NonVN
variable {M : ℕ}

omit [IsSimpleGroup G] in
theorem length_error (hm : (M:ℝ) = X^10) :
    (c.experiment M).pr (fun x => c.product x ∉ ball A (M*l*radiusScale k X^205)) ≤
      selectionError k := by
  have qp := h.critical.radius_exceeds
  have t := endpoint_tail s.stepLaw id (wordBalls A)
    (L:=radiusScale k X ^ 205) (by positivity)
    (δ:=1/radiusScale k X ^ 1000) s.step_length ⌊l⌋₊
  have u := endpoint_tail c.law c.finish (wordBalls A)
    (L:=(⌊l⌋₊:ℝ) * radiusScale k X ^ 205) (by positivity) t M
  refine le_trans (le_trans ((c.experiment M).pr_mono ?_) u) ?_
  · intro x hx hmem
    apply hx
    apply (wordBalls A).mono _ hmem
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.floor_bounds.2
      (Nat.cast_nonneg M)) (by positivity)
  · rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left c.floor_bounds.2 (Nat.cast_nonneg M))
      (by positivity)).trans (c.many_steps hm (by decide))

theorem norm_event {α I : Type*} [Fintype I] (μ : Law α) (f : α → I → ℂ)
    {t : ℝ} (tp : 0 < t) (le : Radial.energy μ f ≤ t^2 / 8) :
    7/8 ≤ μ.pr (fun x => l2Norm (f x) ≤ t) := by
  have up := event_lower μ (fun x => ¬ l2Norm (f x) ≤ t) (F:=fun x => l2Norm (f x)^2)
    (c:=t^2) (fun x => sq_nonneg _) (fun _ hx => pow_le_pow_left₀ tp.le (le_of_not_ge hx) 2)
  rw [Law.pr_not] at up
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  unfold Radial.energy at le
  linarith only [le,up]

noncomputable def radius (M : ℕ) (_c : CutData s l) := √((M:ℝ)*l*s.value)

theorem radius_pos (hm : (M:ℝ)=X^10) : 0 < c.radius M := by
  have xp := h.critical.regime.positive
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  rw [radius,hm]
  positivity

theorem radius_sq (M : ℕ) : (c.radius M)^2 = M*l*s.value := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  exact sq_sqrt (by positivity)

def good {M : ℕ} (x : Trial G l M) : Prop :=
  c.product x ∈ ball A (M*l*radiusScale k X^205) ∧
  l2Norm (c.total x) ≤ 10*c.radius M ∧
  l2Norm (c.actual x - c.total x) ≤ c.radius M / 1000

theorem good_mass (tiny : selectionError k ≤ 1/10^20) (hm : (M:ℝ)=X^10) :
    1/2 ≤ (c.experiment M).pr c.good := by
  have tp := c.radius_pos hm
  have le := c.length_error hm
  rw [Law.pr_not] at le
  have short : 7/8 ≤ (c.experiment M).pr
      (fun x => c.product x ∈ ball A (M*l*radiusScale k X^205)) := by linarith only [le,tiny]
  have b : 7/8 ≤ (c.experiment M).pr (fun x => l2Norm (c.total x) ≤ 10*c.radius M) := by
    apply norm_event _ c.total (by positivity)
    rw [mul_pow,c.radius_sq]
    linarith only [c.total_energy M,Radial.energy_nonneg (c.experiment M) c.total]
  have d : 7/8 ≤ (c.experiment M).pr
      (fun x => l2Norm (c.actual x - c.total x) ≤ c.radius M / 1000) := by
    apply norm_event _ (fun x => c.actual x - c.total x) (by positivity)
    rw [div_pow,c.radius_sq]
    have nn : 0 ≤ M*l*s.value := by rw [← c.radius_sq]; positivity
    linarith only [c.actual_error hm,mul_le_mul_of_nonneg_right tiny nn,nn]
  apply le_trans _ ((c.experiment M).le_pr_and _ _)
  have both := (c.experiment M).le_pr_and (fun x => l2Norm (c.total x) ≤ 10*c.radius M)
    (fun x => l2Norm (c.actual x - c.total x) ≤ c.radius M / 1000)
  linarith only [short,b,d,both]

end BabaiDiameter.CutData
