import BabaiDiameter.Testing.Scale

/-! Absorbing the off-diagonal and collision losses in the chosen even moment. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Scale
open Real
variable (s : Scale) {t : ℝ}

theorem rel (ht : exp (-(3*s.W)) ≤ t) : s.ε ≤ s.ζ/10000*t :=
  s.es.trans (mul_le_mul_of_nonneg_left ht (by have := s.zp; positivity))

theorem room (ht : exp (-(3*s.W)) ≤ t) :
    (1+s.ζ/2)*t+4*s.ε ≤ (1+s.ζ)*t := by
  linarith only [s.rel ht,s.en]

theorem diag_loss (ht : exp (-(3*s.W)) ≤ t) :
    s.diagonal*exp (-(s.h/2)) ≤ (t+s.ε)^(4*s.n) := by
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le
    (ht.trans (le_add_of_nonneg_right s.en)) _)
  rw [diagonal,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [s.lower,s.hpos]

theorem root_loss : exp (s.ζ/20) ≤ 1+s.ζ/10 := by
  rw [show exp (s.ζ/20) = (exp (-(s.ζ/20)))⁻¹ by rw [exp_neg,inv_inv],inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by have := s.zp; positivity))
  linarith only [mul_le_mul_of_nonneg_left s.zs s.zp.le,s.zp]

theorem loss_bound :
    4*(s.τ*s.τ) ≤ exp (s.ζ/20)^(4*s.n) := by
  have e : 4 ≤ exp (s.ζ*s.n/10) := by
    linarith only [add_one_le_exp (s.ζ*s.n/10),s.slack]
  apply le_trans (mul_le_mul_of_nonneg_right e (mul_self_nonneg _))
  rw [τ,← exp_add,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [s.slack]

theorem cond_bound (ht : exp (-(3*s.W)) ≤ t) :
    2*(s.τ*s.τ*(t+s.ε)^(4*s.n) + s.diagonal*exp (-(s.h/2))) ≤
      ((1+s.ζ/2)*t)^(4*s.n) := by
  have tp := (exp_pos _).trans_le ht
  have ep := s.en
  have free : (t+s.ε)^(4*s.n) ≤ s.τ*s.τ*(t+s.ε)^(4*s.n) :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le s.τ_one s.τ_one)
  apply le_trans (b := 4*(s.τ*s.τ)*(t+s.ε)^(4*s.n))
  · linarith only [s.diag_loss ht,free]
  apply le_trans (mul_le_mul_of_nonneg_right s.loss_bound (by positivity))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right s.root_loss (by positivity))
  have zp := s.zp
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (s.rel ht) t) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.zs zp.le) tp.le,
    mul_nonneg zp.le tp.le]

theorem shift_loss :
    2*s.τ*s.τ*s.τ*exp (-(s.ζ*s.n)) ≤ s.ζ*exp (-(2*s.W)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right s.rare (exp_pos _).le)
  have two : 2 ≤ exp s.W := by linarith only [s.wp,add_one_le_exp s.W]
  have p := s.τ_pos
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two p.le) p.le) p.le)
    (exp_pos _).le)
  simp only [τ,← exp_add,exp_le_exp]
  linarith only [s.loss,s.wp]

end BabaiDiameter.Testing.Scale
