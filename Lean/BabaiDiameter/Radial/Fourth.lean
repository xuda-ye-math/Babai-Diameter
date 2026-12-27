import BabaiDiameter.Radial.Orthogonal

/-! A fourth moment estimate for martingales with bounded increments. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix
variable {α I G : Type*} [Group G] [Fintype I] [Fintype α] {μ : Law α} {f : α → I → ℂ}
  {B : ℝ}

theorem fourth_add (v w : I → ℂ) :
    l2Norm (v+w)^4 ≤ l2Norm v^4 + 4*l2Norm v^2*dot v w +
      10*l2Norm v^2*l2Norm w^2 + 2*l2Norm w^4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (dot_abs v w) 2
  rw [sq_abs,mul_pow] at h
  rw [show l2Norm (v+w)^4 = (l2Norm (v+w)^2)^2 by ring,add_sq]
  linarith only [h,sq_nonneg (2*dot v w-l2Norm w^2)]

theorem fourth_one (hf : mean μ f = 0) (hb : ∀ x, l2Norm (f x) ≤ B) (v : I → ℂ) :
    (μ.ex fun a => l2Norm (v+f a)^4) ≤ l2Norm v^4 + 10*l2Norm v^2*B^2 + 2*B^4 := by
  apply le_trans (b:=μ.ex (fun a => l2Norm v^4 + 4*l2Norm v^2*dot v (f a) +
    10*l2Norm v^2*B^2 + 2*B^4))
  · apply μ.ex_mono
    intro a
    refine le_trans (fourth_add _ _) ?_
    gcongr <;> exact hb _
  simp only [Law.ex_add,Law.ex_const_mul,Law.ex_const,dot_zero hf,mul_zero,add_zero,le_refl]

theorem fourth (e : α → G) [DecidableEq I] (U : UnitaryAction G I)
    (hf : mean μ f = 0) (hb : ∀ x, l2Norm (f x) ≤ B) (n : ℕ) :
    ((sample μ n).ex fun x => l2Norm (mart e U f x)^4) ≤ 6*(n:ℝ)^2*B^4 := by
  have le : energy μ f ≤ B^2 :=
    μ.ex_le_const fun x => pow_le_pow_left₀ (l2Norm_nonneg _) (hb x) _
  induction n with
  | zero => simp [mart]
  | succ n ih =>
    rw [ex_snoc]
    simp only [mart_snoc]
    refine le_trans ((sample μ n).ex_mono (fun x => fourth_one
      (zero_apply hf (U.rep (endpoint e x))) (fun a => by
        rw [l2Norm_unitary_mulVec (U.unitary _)]
        exact hb a) (mart e U f x))) ?_
    rw [Law.ex_add,Law.ex_add,Law.ex_const,Law.ex_mul_const,Law.ex_const_mul,Nat.cast_succ]
    have second := (mart_energy e U hf n).le.trans
      (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n))
    unfold energy at second
    linarith only [ih,mul_le_mul_of_nonneg_right second (sq_nonneg B),
      mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (show 0 ≤ B^4 by positivity),
      (show 0 ≤ B^4 by positivity)]

end BabaiDiameter.Radial
