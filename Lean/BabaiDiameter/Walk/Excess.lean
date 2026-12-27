import BabaiDiameter.Walk.Variation

/-! Upper tails measured by the positive part above a squared threshold.
This controls every restriction to a rare event, including after a change of center. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {G : Type*} [Group G] [Fintype G] {α : Type*}

theorem capped_tail [Fintype α] {ν μ : Law α} {b b' C : ℝ} (hb : 0 ≤ b')
    (hd : Dominated μ ν (exp b * 2)) {f : α → ℝ} (cap : cappedMax ν b' f ≤ C) (cp : 0 < C) :
    μ.pr (fun g => 2*C < f g) ≤ 2 * exp (b-b') := by
  classical
  let E := fun g => 2*C < f g
  by_contra! high
  have p : 0 < μ.pr E := lt_trans (by positivity : 0 < 2 * exp (b-b')) high
  have dm : Dominated (μ.cond E) ν (exp b') := by
    intro g
    rw [Law.mass_cond p]
    split
    · rw [div_le_iff₀ p]
      apply le_trans (hd g)
      rw [exp_sub] at high
      have h : 2 * exp b ≤ μ.pr E * exp b' := by
        rw [← div_le_iff₀ (exp_pos _),mul_div_assoc]
        exact high.le
      linarith only [mul_le_mul_of_nonneg_right h (ν.mass_nonneg g)]
    exact mul_nonneg (exp_pos _).le (ν.mass_nonneg _)
  have le : 2*C ≤ (μ.cond E).ex f :=
    Law.const_le_ex_support _ (fun _ hg => le_of_lt ((Law.mem_support_cond p).mp hg).2)
  linarith only [cp,le,(le_cappedMax hb dm f).trans cap]

theorem positive_part_le {u C M : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) (hu : u ≤ M) :
    max (u-C) 0 ≤ M * if C < u then 1 else 0 := by
  split
  · rw [mul_one]
    exact max_le (by linarith) hm
  · next no =>
    rw [mul_zero]
    exact max_le (by linarith) le_rfl

noncomputable def excess (μ : Law G) (v : G → ℝ) (b : ℝ) :=
  μ.ex fun g => max (displacement v g ^ 2 - b) 0

theorem excess_le (μ : Law G) (v : G → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    excess μ v b ≤ stepEnergy μ v :=
  μ.ex_mono fun _ => max_le (sub_le_self _ hb) (sq_nonneg _)

theorem excess_orbit (μ : Law G) (x : G) (v z : G → ℝ) (b : ℝ) :
    excess (signedOrbit μ x) (v+z) b = μ.ex fun g => max (quadratic v x z g - b) 0 :=
  signedOrbit_even μ x (fun g => max (displacement (v+z) g ^ 2 - b) 0)
    (fun g => by rw [displacement_inv])

theorem displacement_change (v w : G → ℝ) (g : G) :
    displacement v g ^ 2 ≤ 2 * (displacement w g ^ 2 + displacement (w-v) g ^ 2) := by
  have eq : increment v g = increment w g - increment (w-v) g := by
    rw [increment_sub,sub_sub_cancel]
  have le := l2Norm_add_sq_le (increment w g) (-(increment (w-v) g))
  rw [← sub_eq_add_neg,← eq,l2Norm_neg] at le
  exact le

theorem excess_change (μ : Law G) (v w : G → ℝ) {b c : ℝ} (h : 2*b ≤ c) :
    excess μ v c ≤ 2 * (excess μ w b + stepEnergy μ (w-v)) := by
  rw [excess,excess,stepEnergy,← Law.ex_add,← Law.ex_const_mul]
  apply μ.ex_mono
  intro g
  refine max_le ?_ (mul_nonneg (by norm_num) (add_nonneg (le_max_right _ _) (sq_nonneg _)))
  linarith only [h,displacement_change v w g,le_max_left (displacement w g^2-b) 0]

theorem energy_on_event (μ : Law G) (v : G → ℝ) (E : G → Prop) [DecidablePred E]
    (b : ℝ) : (μ.ex fun g => if E g then displacement v g^2 else 0) ≤
    excess μ v b + b * μ.pr E := by
  rw [excess,Law.pr_eq,← Law.ex_const_mul,← Law.ex_add]
  apply μ.ex_mono
  intro g
  split
  · rw [mul_one]
    exact (sub_le_iff_le_add.mp (le_max_left _ _))
  · rw [mul_zero,add_zero]
    exact le_max_right _ _

theorem tail_energy (μ : Law G) (v : G → ℝ) {F : ℝ} (fp : 0 ≤ F) :
    (μ.ex fun g => if 10*√F < displacement v g then displacement v g^2 else 0) ≤
      2 * excess μ v (16*F) := by
  rw [excess,← Law.ex_const_mul]
  apply μ.ex_mono
  intro g
  split
  · next high =>
    have u := pow_le_pow_left₀ (show 0 ≤ 10 * √F by positivity) high.le 2
    rw [mul_pow,sq_sqrt fp] at u
    linarith only [u,fp,le_max_left (displacement v g^2-16*F) 0]
  exact mul_nonneg (by norm_num) (le_max_right _ _)

end BabaiDiameter
