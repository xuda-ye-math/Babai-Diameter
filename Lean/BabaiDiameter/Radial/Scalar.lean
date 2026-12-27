import BabaiDiameter.Radial.Potential

/-! Bounds on the relative change of the squared distance. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
variable {p B s u x v w : ℝ}

theorem scale_control (hp : 128 ≤ p) (hb : 1 ≤ B)
    (hs : 2^16 * p^2 * B^2 ≤ s) : 1 ≤ s ∧ 256*p*B^2 ≤ s := by
  have lp : 1 ≤ p := by linarith
  have lb : 1 ≤ B ^ 2 := one_le_pow₀ hb
  have h : 256*p*B^2 ≤ s := by
    exact le_trans (mul_le_mul_of_nonneg_right
      (by nlinarith : 256*p ≤ 2^16*p^2) (sq_nonneg B)) hs
  exact ⟨le_trans (one_le_mul_of_one_le_of_one_le (by linarith) lb) h,h⟩

theorem relative_small (hp : 128 ≤ p) (hb : 1 ≤ B) (hs : 2^16 * p^2 * B^2 ≤ s)
    (xu : 0 ≤ x) (vw : 0 ≤ v) (vb : v ≤ B) (bd : |w| ≤ x * v) :
    |(2*w+v^2)/(s+x^2)| ≤ 1/(128*p) := by
  obtain ⟨sp,sz⟩ := scale_control hp hb hs
  have pp : 0 < p := by linarith
  have bp : 0 < B := by linarith
  have ss := zero_lt_one.trans_le sp
  rw [abs_div,abs_of_pos (show 0 < s+x^2 by positivity),div_le_div_iff₀ (by positivity)
    (by positivity)]
  have a : |2*w+v^2| ≤ 2*(x*B)+B^2 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg v)]
    gcongr
    exact bd.trans (mul_le_mul_of_nonneg_left vb xu)
  linarith only [hs,sz,sq_nonneg (x-256*p*B),mul_le_mul_of_nonneg_right a pp.le,sq_nonneg x]

theorem relative_variance (hp : 128 ≤ p) (hb : 1 ≤ B) (hs : 2^16 * p^2 * B^2 ≤ s)
    (up : 0 ≤ u) : (8*(u/p)+2*B^2)/(s+u)^2 ≤ 4/(p*s) := by
  obtain ⟨sp,sz⟩ := scale_control hp hb hs
  have pp : 0 < p := by linarith
  have ss := zero_lt_one.trans_le sp
  have t : p * B^2 ≤ s := by
    linarith only [sz, mul_nonneg pp.le (sq_nonneg B)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right t ss.le,sq_nonneg (s-u),sq_nonneg u,
    mul_nonneg ss.le up]

variable {α : Type*} {μ : Law α} {f g : α → ℝ}

theorem relative_moments (hp : 128 ≤ p) (hb : 1 ≤ B) (hs : 2^16 * p^2 * B^2 ≤ s)
    (up : 0 ≤ u) (f₀ : μ.ex f = 0) (g₂ : (μ.ex fun x => g x^2) = 1)
    (f₂ : (μ.ex fun x => f x^2) ≤ u/p) (gb : ∀ x, 0 ≤ g x ∧ g x ≤ B) :
    let z := fun x => (2*f x+g x^2)/(s+u)
    μ.ex z = 1/(s+u) ∧ (μ.ex fun x => z x ^ 2) ≤ 4/(p*s) := by
  dsimp only
  constructor
  · rw [Law.ex_div_const,Law.ex_add,Law.ex_const_mul,f₀,g₂,mul_zero,zero_add]
  · refine le_trans ?_ (relative_variance hp hb hs up)
    simp only [div_pow,Law.ex_div_const]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply le_trans (b:=μ.ex (fun x => 8*f x^2 + 2*B^2*g x^2))
    · apply μ.ex_mono
      intro x
      have b := pow_le_pow_left₀ (gb x).1 (gb x).2 2
      linarith only [sq_nonneg (2*f x-g x^2),mul_le_mul_of_nonneg_right b (sq_nonneg (g x))]
    rw [Law.ex_add,Law.ex_const_mul,Law.ex_const_mul,g₂]
    linarith only [f₂]

theorem ex_step (hp : 128 ≤ p) (sp : 1 ≤ s) (up : 0 ≤ u) {z : α → ℝ}
    (small : ∀ x, |z x| ≤ 1/(128*p)) (mean : μ.ex z = 1/(s+u))
    (second : (μ.ex fun x => z x ^ 2) ≤ 4/(p*s)) :
    (μ.ex fun x => potential (p/256) s (u+(s+u)*z x)) ≤ potential (p/256) (s+1) u := by
  have pp : 0 < p := by linarith
  have ss := zero_lt_one.trans_le sp
  have ap : 0 < p/256 := by positivity
  have dp : 0 < s+u := by positivity
  refine le_trans ?_ (time_ratio ap.le sp up)
  apply le_trans (b:=μ.ex (fun x => potential (p/256) s u *
    (1-2*(p/256)*z x+16*(p/256)^2*z x^2)))
  · apply μ.ex_mono
    intro x
    have zp : 0 < 1+z x := by
      have h : 1/(128*p) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith only [h,(abs_le.mp (small x)).1]
    rw [potential_ratio dp zp]
    exact mul_le_mul_of_nonneg_left (step_factor hp (small x)) (potential_pos _ _ _).le
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_sub,Law.ex_const,Law.ex_const_mul,
    Law.ex_const_mul,mean]
  apply mul_le_mul_of_nonneg_left _ (potential_pos _ _ _).le
  rw [← mul_div_assoc,mul_one]
  apply add_le_add_right
  apply le_trans (mul_le_mul_of_nonneg_left second (by positivity))
  field_simp
  linarith

end BabaiDiameter.Radial
