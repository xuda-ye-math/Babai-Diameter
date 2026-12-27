import BabaiDiameter.Moments.Levels

/-! At a short prefix the growth factor is close to the maximal value four. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)} {μ : Law α} {v : α → I → ℂ}
  {n R : ℕ} {E δ t : ℝ}

structure Comparable (μ : Law α) (v : α → I → ℂ) (n : ℕ) (t E : ℝ) : Prop where
  pos : 0 < t
  lower : exp (-E)*t^(2*n) ≤ correlation μ v (2*n)
  upper : correlation μ v (4*n) ≤ t^(4*n)

namespace Comparable
variable (c : Comparable μ v n t E)
include c

theorem positive : 0 < correlation μ v (2*n) :=
  lt_of_lt_of_le (mul_pos (exp_pos _) (pow_pos c.pos _)) c.lower

theorem level_bound (h : Design ν) {r k : ℕ} (eq : n=r+k) :
    4^r * exp (-(2*E)) * correlation μ v (2*n)^2 ≤
      level μ v (fun _ => 1) ν 2 r k := by
  subst n
  have b := h.level_lower μ v r k
  have tp := c.pos
  have e : exp (-(2*E))*t^(4*(r+k)) ≤ correlation μ v (2*(r+k))^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) c.lower 2)
    rw [mul_pow,← exp_nat_mul,← pow_mul]
    norm_num
    rw [show 2*(r+k)*2=4*(r+k) by omega]
  have d := b.trans (mul_le_mul_of_nonneg_right c.upper (level_nonneg _ _ _ _ _ _ _))
  apply le_of_mul_le_mul_left _ (pow_pos tp (4*(r+k)))
  apply le_trans _ d
  linarith only [mul_le_mul_of_nonneg_left e (by positivity :
    (0:ℝ) ≤ 4^r * correlation μ v (2*(r+k))^2)]

theorem early (h : Design ν) (rn : R ≤ n) (gap : 2*E < δ/4*R) :
    ∃ r k : ℕ, n = r+(k+1) ∧ r < R ∧
      (4-δ)*level μ v (fun _ => 1) ν 2 r (k+1) <
        level μ v (fun _ => 1) ν 2 (r+1) k := by
  by_contra! no
  have b (i : ℕ) (hi : i ≤ R) :
      level μ v (fun _ => 1) ν 2 i (n-i) ≤
        4^i * exp (-(δ/4*i)) * correlation μ v (2*n)^2 := by
    induction i with
    | zero =>
      simp only [level_first,Nat.sub_zero,residual,plain_eq,h.plain_second,pow_zero,
        Nat.cast_zero,mul_zero,neg_zero,exp_zero,one_mul,le_refl]
    | succ i ih =>
      have l : i < R := hi
      have nstep : n-(i+1)+1=n-i := by omega
      have le := no i (n-(i+1)) (by omega) l
      rw [nstep] at le
      have up : 4-δ ≤ 4*exp (-(δ/4)) := by linarith only [add_one_le_exp (-(δ/4))]
      refine le.trans ((mul_le_mul_of_nonneg_right up (level_nonneg _ _ _ _ _ _ _)).trans
        ((mul_le_mul_of_nonneg_left (ih l.le) (by positivity)).trans_eq ?_))
      rw [Nat.cast_succ,show -(δ/4*((i:ℝ)+1))=-(δ/4)+ -(δ/4*i) by ring,
        exp_add,pow_succ]
      ring
  have lo := c.level_bound h (show n=R+(n-R) by omega)
  have pp := c.positive
  have lt := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg gap))
      (by positivity : (0:ℝ) < 4^R)) (sq_pos_of_pos pp)
  exact lt.not_ge (lo.trans (b R le_rfl))

end Comparable
end BabaiDiameter.Moments
