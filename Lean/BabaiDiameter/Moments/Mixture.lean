import BabaiDiameter.Moments.Mixed

/-! The conditional norm can be a mixture over arbitrary remaining variables.
The normalized third-moment estimate is stable under such mixtures. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α β : Type*} {μ : Law α} {ν : Law β}

theorem weighted_cube {f x : β → ℝ} {C Q q : ℝ}
    (fp : ∀ b, 0 ≤ f b) (xp : ∀ b, 0 ≤ x b) (qp : 0 ≤ q) (sp : 0 ≤ Q)
    (le : (ν.ex fun b => f b ^ 3) ≤ C*q^3) :
    (ν.ex fun b => 3*Q*x b^2*f b) ≤ 2*q*(ν.ex fun b => x b^3) + Q^3*C*q := by
  rcases qp.eq_or_lt with eq | pos
  · subst q
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at le
    have p (b : β) : 0 ≤ f b^3 := pow_nonneg (fp b) _
    have z := (ν.ex_eq_zero_iff p).mp (le.antisymm (ν.ex_nonneg _ p))
    simp only [mul_zero,zero_mul,add_zero]
    apply ν.ex_le_const_support
    intro b hb
    have eq : f b = 0 := by by_contra hn; exact pow_ne_zero 3 hn (z b hb)
    rw [eq,mul_zero]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero pos.ne')
  rw [← Law.ex_const_mul]
  apply le_trans (b:=ν.ex (fun b => 2*q^3*x b^3 + Q^3*f b^3))
  · apply ν.ex_mono
    intro b
    have a := xp b
    have b0 := fp b
    have h : 0 ≤ 2*q*x b+Q*f b := by positivity
    linarith only [mul_nonneg (sq_nonneg (q*x b-Q*f b)) h]
  rw [Law.ex_add,Law.ex_const_mul,Law.ex_const_mul]
  linarith only [mul_le_mul_of_nonneg_left le (pow_nonneg sp 3)]

theorem mixture_cube {f : β → α → ℝ} {q : α → ℝ} {C : ℝ}
    (μ : Law α) (fp : ∀ b a, 0 ≤ f b a) (qp : ∀ a, 0 ≤ q a)
    (avg : ∀ a, (ν.ex fun b => f b a) = q a)
    (le : ∀ a, (ν.ex fun b => f b a ^ 3) ≤ C*q a^3) :
    (ν.ex fun b => (μ.ex (f b))^3) ≤ C*(μ.ex q)^3 := by
  let x := fun b => μ.ex (f b)
  have xp (b : β) : 0 ≤ x b := μ.ex_nonneg _ (fp b)
  have eq : ν.ex x = μ.ex q := (ν.ex_comm μ f).trans (μ.ex_congr avg)
  have p := μ.ex_nonneg _ qp
  rcases p.eq_or_lt with hz | hp
  · rw [← hz] at eq ⊢
    have z := (ν.ex_eq_zero_iff xp).mp eq
    refine ν.ex_le_const_support (fun b hb => ?_)
    change x b ^ 3 ≤ _
    rw [z b hb]
    simp
  have step (a : α) := weighted_cube (fun b => fp b a) xp (qp a) hp.le (le a)
  have h := μ.ex_mono step
  rw [Law.ex_comm,Law.ex_add,Law.ex_mul_const,Law.ex_const_mul,Law.ex_const_mul] at h
  have lhs : (ν.ex fun b => μ.ex fun a => 3*μ.ex q * x b ^ 2 * f b a) =
      3*μ.ex q * (ν.ex fun b => x b^3) := by
    rw [← ν.ex_const_mul]
    apply ν.ex_congr
    intro b
    rw [Law.ex_const_mul]
    change 3*μ.ex q*x b^2*x b = _
    ring
  rw [lhs] at h
  apply le_of_mul_le_mul_left _ hp
  change μ.ex q * (ν.ex fun b => x b^3) ≤ _
  linarith only [h]

end BabaiDiameter.Moments
